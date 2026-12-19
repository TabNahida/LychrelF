"""Period-independent exploration of normalized returning-core candidates.

Candidate generation uses only proved necessary endpoint and b+1 conditions.
Every explored orbit retains its actual width; it is allowed to leave the
starting-width bound. See docs/normalized-core-termination.md.
"""

from .core_endpoints import endpoint_ladder, normalize_core


def candidate_blocks(base, width):
    """Yield (first digit, last digit, middle-value range), without overlap."""
    ladder = endpoint_ladder(base)
    if isinstance(width, bool) or not isinstance(width, int):
        raise TypeError('width must be an integer')
    if width < 0:
        raise ValueError('width must be nonnegative')
    if width < 2:
        return
    sign = (-1)**width
    for last in ladder:
        for first in (last-1, last):
            residue = (last-(first+1)*sign) % (base+1)
            yield first, last, range(residue, base**(width-2), base+1)


def candidate_count(base, width):
    return sum(max(0, (middle.stop-1-middle.start)//middle.step+1)
               for _, _, middle in candidate_blocks(base, width))


def normalized_candidates(base, width):
    """Every normalized cycle member of the stated width occurs exactly once."""
    for first, last, middle_range in candidate_blocks(base, width):
        prefix = first*base**(width-1)+last
        for middle in middle_range:
            yield prefix+base*middle


def _reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def normalized_step(value, base, width):
    """Return (value, width, absorbed pairs), or a precise failure label."""
    bound = base**width
    z = value+base*_reverse_width(value, base, width)+base-1-bound
    if not 0 <= z < base*bound:
        return 'central_outside_width'
    image = z+1+_reverse_width(z, base, width+1)
    if not 0 <= image < base*bound:
        return 'image_outside_width'
    return normalize_core(image, base, width+1)


def explore_normalized_core(value, base, width, *, max_steps=1024, max_width=2048):
    """Follow the actual orbit until failure, repetition, or an explicit cap.

    A failed orbit cannot contain a periodic core. A repetition certifies
    the normalized core equation only; compatible outer words and full
    nonpalindromicity remain separate requirements.
    """
    value, width, initial_padding = normalize_core(value, base, width)
    for name, bound in (('max_steps', max_steps), ('max_width', max_width)):
        if isinstance(bound, bool) or not isinstance(bound, int) or bound < 1:
            raise ValueError(f'{name} must be a positive integer')
    seen, path, total_padding = {}, [], 0
    largest_width = width
    for step in range(max_steps+1):
        key = (value, width)
        if key in seen:
            start, earlier_padding = seen[key]
            period = step-start
            gain = total_padding-earlier_padding
            assert period == 2*gain and gain > 0
            return {'status': 'normalized_cycle_found', 'steps_completed': step,
                    'maximum_visited_width': largest_width,
                    'initial_padding_removed': initial_padding,
                    'cycle_start': start, 'period_core_steps': period,
                    'ordinary_reverse_add_period': 2*period, 'shell_gain': gain,
                    'cycle': path[start:]}
        if width > max_width or step == max_steps:
            return {'status': 'unresolved_width_limit' if width > max_width else 'unresolved_step_limit',
                    'steps_completed': step, 'maximum_visited_width': largest_width,
                    'terminal_value': str(value), 'terminal_width': width,
                    'initial_padding_removed': initial_padding}
        seen[key] = (step, total_padding)
        result = normalized_step(value, base, width)
        if isinstance(result, str):
            return {'status': result, 'steps_completed': step,
                    'maximum_visited_width': largest_width,
                    'terminal_value': str(value), 'terminal_width': width,
                    'initial_padding_removed': initial_padding}
        image, image_width, absorbed = result
        path.append({'value': str(value), 'width': width, 'absorbed_pairs': absorbed})
        value, width = image, image_width
        total_padding += absorbed
        largest_width = max(largest_width, width)
    raise AssertionError('bounded loop must return')
