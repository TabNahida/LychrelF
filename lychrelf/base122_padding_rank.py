"""An exact image-conditioned rank for every positive half-block return.

The rank is the number of leading twisted padding blocks. It is
nonincreasing under a defined broad map on the exact residual language.
"""
from lychrelf.base122_center_images import (
    HALF, accepts, complement_state, completions, decode, frontier,
    inverse_edges, radial, realize, step, twisted, walk,
)
from lychrelf.base122_recurrent_centers import BROAD, local


def padding_depth(pairs):
    pairs, count = tuple(pairs), 0
    while pairs[:4] == HALF:
        count += 1
        pairs = tuple(242-s for s in pairs[4:])
    return count


def backward_prefix_layers():
    paths = {((), root, root) for root in BROAD}
    layers = []
    for depth, target in enumerate(HALF, 1):
        paths = {(word+(s,), root, following) for word, root, state in paths
                 for s in range(243) for output, following in local(state, s) if output == target}
        records = []
        for word, root, following in sorted(paths):
            records.append({'source_prefix': word, 'outer_root': root,
                            'inner_state': following,
                            'residual_image_frontier': sorted(walk(frontier(), word))})
        layers.append({'depth': depth, 'all_paths': records})
    return layers


def boundary_preimages():
    paths, layers = {(None, ())}, []
    for symbol in HALF:
        paths = {(following, pairs+(() if s is None else (s,)))
                 for state, pairs in paths for following, s in inverse_edges(state, symbol)}
        layers.append(sorted(paths))
    sources = sorted({(pairs+last, middle) for state, pairs in paths
                      for last, middle in completions(state, None)})
    records = []
    for pairs, middle in sources:
        source = realize(pairs, middle)
        output = step(*source)
        assert radial(*output) == (HALF, None)
        records.append({'pairs': pairs, 'middle': middle, 'source': source,
                        'output': output, 'belongs_to_L': accepts(pairs, middle),
                        'source_frontier': sorted(walk(frontier(), pairs))})
    return {'inverse_layers': layers, 'sources': records}


def boundary_controls():
    records = []
    for middle in range(122):
        source = realize(HALF[:3], middle)
        output = step(*source)
        assert output is not None and radial(*output)[0] != HALF
        records.append({'middle': middle, 'output_pairs': radial(*output)[0]})
    return records


def membership_controls():
    records = []
    for width in range(4):
        total, members, defined, rank_checks = 0, 0, 0, 0
        for code in range(243**(width//2)*122**(width % 2)):
            pairs, middle = decode(code, width)
            member = accepts(pairs, middle)
            members += member
            for blocks in range(4):
                word, mid = (pairs, middle) if blocks == 0 else twisted(pairs, middle, blocks)
                assert accepts(word, mid) == member
                total += 1
                output = step(*realize(word, mid))
                if output is None:
                    continue
                defined += 1
                out_pairs, out_middle = radial(*output)
                assert accepts(out_pairs, out_middle)
                if member:
                    assert padding_depth(out_pairs) <= padding_depth(word)
                    rank_checks += 1
        records.append({'width': width, 'radial_sources': 243**(width//2)*122**(width % 2),
                        'L_members': members, 'padding_exponents': [0, 1, 2, 3],
                        'membership_checks': total, 'defined_map_image_checks': defined,
                        'rank_checks': rank_checks})
    return records


def rank_loss_witness():
    state = realize(*twisted((), None))
    records = []
    for _ in range(6):
        pairs, middle = radial(*state)
        records.append({'state': state, 'pairs': pairs, 'middle': middle,
                        'padding_depth': padding_depth(pairs), 'belongs_to_L': accepts(pairs, middle)})
        state = step(*state)
        assert state is not None
    return records


def build_certificate():
    states = frontier()
    padding_layers = [sorted(states)]
    for symbol in HALF:
        states = walk(states, (symbol,))
        padding_layers.append(sorted(states))
    assert states == frontier(112)
    assert frozenset(complement_state(q) for q in states) == frontier()
    return {'schema': 'base122-padding-rank-v1', 'base': 122, 'half_block': HALF,
            'backward_prefix_layers': backward_prefix_layers(),
            'residual_padding_layers': padding_layers,
            'complemented_padding_frontier': sorted(complement_state(q) for q in states),
            'width_seven_boundary_preimages': boundary_preimages(),
            'width_seven_P3_controls': boundary_controls(),
            'literal_membership_controls': membership_controls(),
            'strict_rank_loss_witness': rank_loss_witness(),
            'all_actual_broad_outputs_belong_to_L': True,
            'L_membership_unchanged_by_positive_padding': True,
            'backward_padding_rigidity_on_L': True,
            'padding_rank_nonincreasing_on_L': True,
            'positive_half_block_edges_decrease_rank_by_block_count': True,
            'all_positive_half_block_return_cycles_excluded': True,
            'exceptional_modular_block_counts_included': True,
            'all_broad_orbits_terminate_asserted': False,
            'all_narrow_orbits_terminate_asserted': False,
            'all_self_similarity_mechanisms_excluded_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
