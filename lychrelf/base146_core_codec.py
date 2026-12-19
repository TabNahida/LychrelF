"""Complete reversible literal codes for returning cores in base 146.

Code symbols 1,L,K have weights 1,13,14. Two auxiliary languages E,R
are essential: prefix K is the fixed context only in the main language.
The complete graph-elimination proof is in docs/base146-core-codec.md.
"""

BASE = 146
WEIGHTS = {"1": 1, "L": 13, "K": 14}
W = (36, 10, 92, 9, 37)
F = (72, 92, 59, 58, 91, 73)
A = (36, 82, 112, 49, 55, 72)
B = (72, 55, 50, 111, 81, 37)
M, ZERO = (145,), (0,)
bar = lambda word: tuple(145-d for d in word)
ALPHA, BETA = ZERO + bar(F), ZERO + bar(W)


def _half_step(word, raw):
    low, result, carry = word[::-1], [], 0 if raw else 1
    for i in range(len(word) + int(raw)):
        total = carry
        if raw:
            total += low[i] if i < len(word) else -1
            total += word[i-1] if i else 145
        else:
            total += low[i] + word[i]
        carry, digit = divmod(total, BASE)
        result.append(digit)
    if carry:
        raise ValueError("word lies outside the core half-step's fixed-width domain")
    return tuple(reversed(result))


def _image(word):
    return _half_step(_half_step(word, True), False)


def _unshift(word):
    padded = _image(word)
    if len(padded) < 3 or padded[0] != 145 or padded[-1] != 0:
        raise ValueError("word has no returning predecessor")
    previous = padded[1:-1]
    if _image(previous) != word:
        raise ValueError("word has no returning predecessor")
    return previous


def _strip(word, left, right):
    if (len(word) <= len(left)+len(right) or word[:len(left)] != left
            or word[-len(right):] != right):
        raise ValueError("word does not match the required literal context")
    return word[len(left):-len(right)]


class Base146CoreCodec:
    """Bijection between all finite 1,L,K strings and the complete language."""

    base = BASE
    weights = WEIGHTS

    def _encode(self, code, state):
        if not isinstance(code, str) or any(symbol not in WEIGHTS for symbol in code):
            raise ValueError("a code must be a finite string over 1,L,K")
        frames = []
        for symbol in code:
            if state == "T":
                if symbol == "1":
                    frames.append(((), (), True))
                elif symbol == "L":
                    frames.append((W, M+W, False))
                    state = "E"
                else:
                    frames.append((A+M, ZERO+B, False))
            elif state == "E":
                if symbol == "1":
                    frames.append((ZERO, M, False))
                    state = "R"
                elif symbol == "L":
                    frames.append((ALPHA+M, ALPHA, False))
                    state = "T"
                else:
                    frames.append((ZERO+B, M+A, False))
            else:
                if symbol == "1":
                    state = "E"
                elif symbol == "L":
                    frames.append((BETA+M, BETA, True))
                    state = "T"
                else:
                    frames.append((ZERO+bar(A), M+bar(B), False))
        word = {"T": W, "E": ALPHA, "R": BETA}[state]
        for left, right, shift in reversed(frames):
            if shift:
                word = _image(word)
            word = left + word + right
        return word

    def encode(self, code):
        return self._encode(code, "T")

    def encode_auxiliary(self, code, state):
        """Encode E or R; these auxiliary words need not be returning cores."""
        if state not in ("E", "R"):
            raise ValueError("auxiliary state must be E or R")
        return self._encode(code, state)

    def encode_chain(self, code):
        word = self.encode(code)
        z = _half_step(word, True)
        f = _half_step(z, False)
        y = _half_step(f, True)
        if _half_step(y, False) != M + word + ZERO:
            raise ValueError("encoded core does not return")
        return word, z, f, y

    def _decode(self, digits, initial_state):
        try:
            original = tuple(digits)
        except TypeError as error:
            raise ValueError("a nonempty sequence of base-146 digits is required") from error
        if not original or any(type(d) is not int or not 0 <= d < BASE for d in original):
            raise ValueError("a nonempty sequence of base-146 digits is required")
        word, state, parts = original, initial_state, []
        while True:
            if word == {"T": W, "E": ALPHA, "R": BETA}[state]:
                break
            if state == "T":
                exponent = 0
                while len(word) >= 3 and word[0] == 145 and word[-1] == 0:
                    word, exponent = word[1:-1], exponent+2
                if word[-1] == 73:
                    word, exponent = _unshift(word), exponent+1
                if exponent:
                    parts.append("1"*exponent)
                    continue
                if word[:2] == A[:2]:
                    word = _strip(word, A+M, ZERO+B)
                    parts.append("K")
                else:
                    word = _strip(word, W, M+W)
                    state = "E"
                    parts.append("L")
            elif state == "E":
                if word[:2] == (0, 0):
                    word = _strip(word, ZERO, M)
                    state = "R"
                    parts.append("1")
                elif word[:2] == (0, B[0]):
                    word = _strip(word, ZERO+B, M+A)
                    parts.append("K")
                else:
                    word = _strip(word, ALPHA+M, ALPHA)
                    state = "T"
                    parts.append("L")
            else:
                if word[:3] == (ZERO+bar(A))[:3]:
                    word = _strip(word, ZERO+bar(A), M+bar(B))
                    parts.append("K")
                elif word[:3] == BETA[:3]:
                    word = _unshift(_strip(word, BETA+M, BETA))
                    state = "T"
                    parts.append("L")
                else:
                    state = "E"
                    parts.append("1")
        code = "".join(parts)
        if self._encode(code, initial_state) != original:
            raise ValueError("word does not match its reconstructed code")
        return code

    def decode(self, digits):
        return self._decode(digits, "T")

    def decode_auxiliary(self, digits, state):
        if state not in ("E", "R"):
            raise ValueError("auxiliary state must be E or R")
        return self._decode(digits, state)
