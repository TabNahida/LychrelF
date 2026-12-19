"""Exact critical-graph and overflow-word compression at the upper bound."""

from .exterior_automaton import bulk_preserving_rotation_representative, exterior_cycle_bound


def exterior_critical_components(base, growth_coefficient, period_coefficient):
    """Retain precisely the zero-cost endpoint edges lying on cycles."""
    bound = exterior_cycle_bound(base, growth_coefficient, period_coefficient)
    if not bound["certified"]:
        raise ValueError("the supplied exterior bound has no potential certificate")
    states = [tuple(row["state"]) for row in bound["potentials"]]
    tight = [edge for edge in bound["edges"] if edge["reduced_cost"] == 0]
    reachable = {state: {state} for state in states}
    for edge in tight:
        reachable[edge["source"]].add(edge["target"])
    for intermediate in states:
        for source in states:
            if intermediate in reachable[source]:
                reachable[source].update(reachable[intermediate])
    components, assigned = [], set()
    for state in states:
        if state in assigned:
            continue
        component = {other for other in states
                     if other in reachable[state] and state in reachable[other]}
        assigned.update(component)
        edges = [edge for edge in tight if edge["source"] in component and edge["target"] in component]
        if edges:
            components.append({"states": sorted(component), "edges": edges})
    return {"bound": bound, "zero_reduced_cost_edges": tight,
            "cyclic_components": components,
            "cyclic_edge_count": sum(len(component["edges"]) for component in components)}


def _primitive_period(word):
    return next(size for size in range(1, len(word)+1)
                if len(word) % size == 0 and word == word[:size]*(len(word)//size))


def base_six_upper_bound_words(period, *, bulk_period=4):
    """Enumerate the exact upper-growth endpoint language using return atoms.

    A nonalternating word is a cyclic rotation of a concatenation of
    W(a,t)=0(01)**a 0(01)**t 11, a in {0,1}, t >= 0. Each atom uses
    2+a+t units of half-length. Carry choices are retained separately in
    the critical graph; this function classifies overflow words only.
    """
    if isinstance(period, bool) or not isinstance(period, int) or period < 2 or period % 2:
        raise ValueError("period must be a positive even integer at least two")
    if (isinstance(bulk_period, bool) or not isinstance(bulk_period, int)
            or bulk_period < 1 or period % bulk_period):
        raise ValueError("bulk_period must positively divide period")
    anchored = {}

    def concatenate(prefix, atoms):
        if len(prefix) == period:
            assert prefix not in anchored or anchored[prefix] == atoms
            anchored[prefix] = atoms
            return
        remaining = period-len(prefix)
        for a in (0, 1):
            for t in range((remaining-4)//2-a+1):
                atom = (0,)+(0, 1)*a+(0,)+(0, 1)*t+(1, 1)
                concatenate(prefix+atom, atoms+((a, t),))

    concatenate((), ())
    witnesses = {}
    for word, atoms in sorted(anchored.items()):
        for shift in range(period):
            rotated = word[shift:]+word[:shift]
            witnesses.setdefault(rotated, {"kind": "return_atom_concatenation",
                                           "anchor_word": word, "rotation_from_anchor": shift,
                                           "atoms": atoms})
    for first in (0, 1):
        word = (first, 1-first)*(period//2)
        witnesses[word] = {"kind": "alternating"}
    representatives = sorted({bulk_preserving_rotation_representative(word, bulk_period)
                              for word in witnesses})
    return {
        "period": period, "growth": period//2, "bulk_period": bulk_period,
        "atom_formula": "0 (01)^a 0 (01)^t 11, a in {0,1}, t >= 0",
        "atom_half_length": "2+a+t", "required_total_half_length": period//2,
        "anchored_words": [{"word": word, "atoms": atoms} for word, atoms in sorted(anchored.items())],
        "anchored_word_count": len(anchored),
        "all_cyclic_word_count": len(witnesses),
        "unrestricted_rotation_class_count": len({min(word[i:]+word[:i] for i in range(period))
                                                   for word in witnesses}),
        "bulk_preserving_representative_count": len(representatives),
        "representatives": [{"word": word, "primitive_overflow_period": _primitive_period(word),
                             "witness": witnesses[word]} for word in representatives],
        "scope": "closed endpoint walks attaining g=p/2, with all bulk alignments retained",
        "full_interior_carry_closure_decided": False,
        "proof_document": "docs/exterior-equality-language.md"}
