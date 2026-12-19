"""Published non-palindromic reverse-and-add families for several bases.

These are David Seal's known constructions, posted in January 1996 and
reproduced by MathPages. They are reference cases, not new discoveries.
``digits`` is a canonical, most-significant-first numeral, unlike the
least-significant-first tuples used by ``lychrelf.core``. A period denotes
a return to the same growing family, not a repeated integer value.
"""


SEAL_SOURCE = "https://www.mathpages.com/home/dseal.htm"

KNOWN_EXAMPLES = {
    4: {
        "digits": "103320200023" + "22" + "302333113230",
        "source": SEAL_SOURCE,
        "expected_period": 6,
        "description": (
            "David Seal's published base-4 representative cycle. The central "
            "run initially has two 2s and gains three 2s every six steps."
        ),
    },
    11: {
        "digits": (
            "1246277" + "A"
            + "A170352495681825A5026571A506181864A5143171"
            + "0" + "0872542"
        ),
        "source": SEAL_SOURCE,
        "expected_period": 6,
        "description": (
            "David Seal's published base-11 family at n=1. The variable "
            "A and 0 blocks each grow by one digit every six steps."
        ),
    },
    17: {
        "digits": (
            "10023AB83E3B983CFGEC556G4G010" + "00"
            + "0FGCG10FG505GF020CGF" + "GG"
            + "GG11G4F655DDGGB299B3D38BB320G"
        ),
        "source": SEAL_SOURCE,
        "expected_period": 6,
        "description": (
            "David Seal's published base-17 family at n=2. The variable "
            "0 and G blocks each grow by one digit every six steps."
        ),
    },
    26: {
        "digits": "1N5ELA6C" + "PP" + "P6E7" + "00" + "0D59ME5N",
        "source": SEAL_SOURCE,
        "expected_period": 4,
        "description": (
            "David Seal's published base-26 family at n=2. The variable "
            "P and 0 blocks each grow by one digit every four steps. "
            "L denotes the digit twenty-one."
        ),
    },
}


def parse_seed(text: str, base: int) -> int:
    """Parse a canonical most-first numeral in base 2 through 36.

    ASCII letters are case-insensitive. Signs, whitespace, underscores,
    prefixes, and leading zeros (except the numeral ``0``) are rejected.
    The returned integer can be passed to ``core.digits_from_int``.
    """
    if isinstance(base, bool) or not isinstance(base, int):
        raise TypeError("base must be an integer")
    if not 2 <= base <= 36:
        raise ValueError("text numerals require a base between 2 and 36")
    if not isinstance(text, str):
        raise TypeError("text must be a string")
    if not text:
        raise ValueError("text must not be empty")
    if len(text) > 1 and text[0] == "0":
        raise ValueError("a canonical numeral must not have leading zeros")
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:base]
    if not text.isascii() or any(digit not in alphabet for digit in text.upper()):
        raise ValueError("text contains a digit or character invalid for its base")
    return int(text, base)
