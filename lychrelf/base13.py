"""Ordinary base-13 Lychrel families. See docs/base13-one-run.md."""

# Left and right words are both in normal (most significant first) order.
# Each successive edge inserts its words INSIDE the preceding pair.
BLOCKS = {
    "RO": ("127A6", "45A82"),
    "OA": ("52868", "67692"),
    "OC": ("54C3A7C928036C3CA3A32B27198", "C79183A14A2AC40620939B7B2C5"),
    "AB": ("64C7A63232983C907C6B87A434CBA", "59B0425A79A5C809048814226A805"),
    "BC": ("578807B8B8A16468", "C76561B7A9C6C798"),
    "CD": ("05269A9A34903C5061452898012", "731C8A72532704C3C844B8AA624"),
    "DA": ("7544C514142B68", "676B1523060534"),
    "BX": ("486AA0C0027C1C48", "894C1B7211BC9A69"),
    "DY": ("84622C0CCA50B084", "4380B15ABB103263"),
}
ROUTES = {
    "AX": ("ROA", "BCDA", "BX"),
    "AY": ("ROA", "BCDA", "BCDY"),
    "CX": ("ROC", "DABC", "DABX"),
    "CY": ("ROC", "DABC", "DY"),
}


def base13_word(k=0, *, loops=0, branch="AX"):
    """Return a proved Lychrel word with A=10, B=11, C=12.

    Ten reverse-and-add steps replace k by k+3, keeping the same
    nonnegative loop count and branch. No leading zero is needed.
    """
    if any(type(n) is not int or n < 0 for n in (k, loops)):
        raise ValueError("k and loops must be nonnegative integers")
    if branch not in ROUTES:
        raise ValueError("branch must be AX, AY, CX or CY")
    head, loop, tail = ROUTES[branch]
    route = head + loop*loops + tail
    left, right = zip(*(BLOCKS[a+b] for a, b in zip(route, route[1:])))
    digit = "8" if branch.endswith("X") else "4"
    return "".join(left) + digit*k + "".join(reversed(right))
