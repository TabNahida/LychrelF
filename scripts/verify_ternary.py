#!/usr/bin/env python3
"""Standalone three-point proof of a ternary reverse-and-add family.

No imports are needed. See docs/ternary-lychrel.md for the degree bound.
"""

SEED = "10221020021210010022221121210022222100110212112010012222211021220200010100120202201000"
SHORT = "100000010001120000000000100002202221112100220121122200120120100"


def step(word):
    n = int(word, 3) + int(word[::-1], 3)
    digits = []
    while n:
        n, r = divmod(n, 3)
        digits.append(str(r))
    return "".join(reversed(digits))


def insert(word, i, k):
    left = "02202"[i % 5]
    right = "20020"[i % 5]
    return word[:7] + left*k + word[7:-7] + right*k + word[-7:]


def verify():
    if len(SEED) != 86 or int(SEED, 3) != 47106480716982528063238617216632341636176:
        raise ValueError("wrong seed")
    word = SEED
    for i in range(20):
        if word[0] == "0" or word[:7] == word[:-8:-1]:
            raise ValueError(f"bad ends at phase {i}")
        following = step(word)
        for k in range(3):
            if step(insert(word, i, k)) != insert(following, i+1, k):
                raise ValueError(f"bad transition at phase {i} and k={k}")
        word = following
    if word != insert(SEED, 0, 6):
        raise ValueError("failed to close")
    word = SHORT
    if len(word) != 63 or int(word, 3) != 381698223879930462812214215217:
        raise ValueError("wrong short seed")
    for i in range(55):
        if word == word[::-1]:
            raise ValueError(f"palindrome at step {i}")
        word = step(word)
    if word != insert(SEED, 0, 5):
        raise ValueError("short seed failed to join")


if __name__ == "__main__":
    verify()
    print("20 quadratic identities, 20 end mismatches and a 55-step entrance verified")
