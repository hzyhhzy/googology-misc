"""Proved subcases of the unrestricted backwards-parent problem.

None is an explicit gap. The search budget limits only optional rewrites.
No agreement on a finite sample is used to infer a rank.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import plus, times_power, next_epsilon, times
from free_bms import Row, Column, validate, control, matrix_text, parse, marked, restart, turn, compact_rows
from free_box import Box, ranges, bypass, window, windows
from free_scan import normalize as scan_nf
from free_cycle import solve as cycle_solve
from free_local import solve as local_solve
from free_fan import fan, red as fan_red
from free_fan_length import solve as fan_solve
from free_fill import complete, reduce
from free_private import options as private_options
import free_period
import free_rotate
import free_lift
import free_splice
import free_forest
import free_flat
import free_bounds
import free_upper_box
import free_transfer
import free_contract
import free_flat_limit
import free_flat_replay
import free_port_limit
import free_period_root
import free_period_tail
import free_envelope
import free_deferred
import free_guard
import free_demote
import free_duplicate
import free_terminal
import free_terminal_cut
import free_fan_cut
import free_cap
import free_adjacent
import free_passive
import free_triple
import free_jword
import free_jstack
import free_jlayers
import free_shield
import free_third
import free_visible
import free_peel
import free_weighted
import free_flexible
import free_activity
import free_frontier
import free_eventual
import free_rise
import free_ladder
import free_surround
import free_open
import free_open_nested
import free_open_balanced
import free_port_word
import free_port_marks
import free_port_cross
import free_anchored
import free_projective
import free_projective_terminal
import free_colour
import free_primed
import free_single
import free_single_length
import free_major
import free_stable
import free_stable_period
import free_packet_return
import free_double_return
import free_passive_series
import free_elevate
import free_stratum
import free_elevate_late
import free_elevate_critical
import free_marker
import free_repeat_root
import free_root_band
import free_late
import free_critical
import free_separate
import free_absorb
import free_flow_length
import free_dual
import free_band
import free_low_prefix
import free_low_layers
import free_after_mark
import free_delayed_root
import free_root_bound
import free_twin
import free_indirect
import free_small
import free_below
import free_decide
from free_projection import free_cutoff
import free_threshold
import free_positive
import free_outer_lift
import free_pulses
import free_loose
import free_port
import free_replay
import free_levels
import free_silent
import free_exterior
import free_signal
import free_fixed
import free_frag
import free_split
import free_overlap
import free_endpoint
import free_alternating
import free_cone
import free_bridge
from free_peak import peak, normalize as peak_nf
from free_rows import compress
from free_unary import unary
from parents import diagonal, standard

LOWER_MOVES = free_bounds.lower_moves + (
    (free_guard.shorten_inner,'short-guard'),
    (free_contract.candidates,'contract'),
)


class Result(NamedTuple):
    answer: Row
    proof: tuple[str,...]

    def by(self, step: str):
        return Result(self.answer,(step,)+self.proof)


def pad(p: Row,h: int) -> Row:
    return tuple(c+(0,)*(h-len(c)) for c in p)


@lru_cache(2048)
def marked_nf(p: Row) -> Row:
    from marked_fast import solve
    return solve(p).answer


def last(p: Row) -> tuple[int,int]:
    if not p:
        return 0,0
    m=control(p[-1])
    return (m,p[-1][m-1]) if m else (0,0)


def detached(p: Row) -> int:
    left=len(p)-1
    j=left
    while 0<left and left<=j:
        left=min(left,min((x-1 for x in p[j] if x),default=left))
        j-=1
    return left


def letter_kind(c: Column) -> str | None:
    if not any(c):
        return 'root'
    if sum(x!=0 for x in c)==1 and max(c)==1:
        return 'low' if c[0] else 'clear'
    if c[0]==1 and sum(c[1:])==1:
        return 'star'
    return None


@lru_cache(8192)
def simple_red(p: Row, n: Row) -> Row | None:
    """Count of surviving copies of the low zero of column one, when immediate."""
    if not p:
        return ()
    h=len(p[0])
    if all(c[0] for c in p[1:]):
        return n
    if not any(c[0]==1 for c in p):
        return diagonal(h,1)
    if h==3 and p[:2]==free_jlayers.P[:2] and all(c[0] not in (1,2) for c in p[2:]):
        # No suffix cut can add a copy of the original low zero.
        return p[:2]
    if h==2 and (x:=free_cutoff.projection(p,{1})):
        return x
    if fan(p):
        return fan_red(p)
    if h==2 and (s:=free_band.state(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_low_prefix.auto(p)):
        assert n==s[0],(p,n,s)
        return s[1]
    if h==2 and (s:=free_low_layers.auto(p,True)):return s
    if h==2 and (s:=free_port_marks.red(p)):return s
    if h==2 and (s:=free_port_cross.red(p)):return s
    if h==2 and (s:=free_anchored.red(p)):return s
    if h==2 and (s:=free_projective.direct(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_projective.red(p)):return s
    if h==2 and (s:=free_projective_terminal.solve(p)):
        assert n==s,(p,n,s)
        return s
    if h>=2 and (s:=free_terminal_cut.solve(p,read_prefix)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_fan_cut.solve(p,read_prefix)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_flat_limit.solve(p,read_prefix)):
        assert n==s[0],(p,n,s)
        return s[1]
    if h==2 and (s:=free_flat_replay.solve(p,read_prefix)):
        assert n==s[0],(p,n,s)
        return s[1]
    if h==2 and (s:=free_port_limit.solve(p,read_prefix)):
        assert n==s[0],(p,n,s)
        return s[1]
    if h==2 and (v:=free_passive_series.solve(p,read_prefix)):
        return v.x
    if h==2 and (v:=free_period_root.certificate(p)) and v.s==2:
        return n
    if h==2 and (s:=free_transfer.quick(p)):
        assert n==s[0],(p,n,s)
        return s[0]
    if h==2 and (s:=free_after_mark.auto(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_delayed_root.auto(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_root_bound.auto(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_twin.auto(p)):
        assert n==s.n,(p,n,s)
        return s.x
    if h==2 and (s:=free_indirect.auto(p,True)):return s
    if h==2 and (t:=p[-1][1]) and free_surround.gate(p,t,len(p)):
        if a:=normalize(p[:t-1],budget=0):
            if hit:=free_surround.finish(p,a.answer,simple_red(p[:t-1],a.answer)):
                return hit[1]
    if free_lift.domain(p):
        return free_lift.solve(p).x
    if h==2 and (a:=free_colour.red(p)):
        return a
    if h==2 and (a:=free_outer_lift.red(p)):
        return a
    if h==2 and (v:=free_pulses.solve(p)):
        return v.x
    if h==2 and (a:=free_loose.red(p)):
        return a
    if h==2 and (a:=free_primed.red(p)):
        return a
    if h==2 and (a:=free_single.red(p)):
        return a
    if h==2 and (a:=free_major.red(p)):
        return a
    if h==2 and (a:=free_stable.red(p)):
        return a
    if h==2 and (a:=free_root_band.red(p)):
        return a
    if h==2 and (a:=free_elevate.red(p)):
        return a
    if h==2 and (a:=free_stratum.red(p)):
        return a
    if h==2 and (a:=free_elevate_late.red(p)):
        return a
    if h==2 and (a:=free_elevate_critical.red(p)):
        return a
    if h==2 and (a:=free_late.red(p)):
        return a
    if h==2 and (a:=free_critical.red(p)):
        return a
    if h==2 and (s:=free_flexible.tree(p)):
        return s.x
    if h==2 and (v:=free_replay.solve(p)):
        return v.x
    if h==2 and (v:=free_levels.solve(p)):
        return v.x
    if h==2 and (b:=free_replay.split(p)) and (u:=normalize(p[:-1],budget=0)):
        if v:=free_replay.low(p,u.answer,simple_red(p[:-1],u.answer)):
            return v.x
    if (z:=free_forest.red(p)):
        return z
    if (v:=local_solve(p)):
        assert v.rank==n
        return v.red
    if len(p)>2 and h==2 and p[-1]==(0,len(p)-1) and p[-2][-1]==1:
        if (v:=normalize(p[:-1],budget=0)) and (x:=simple_red(p[:-1],v.answer)):
            return x
    if letter_kind(p[-1])=='star':
        # X(P G)=E^+(X(P)), independently of the total length.
        if (v:=normalize(p[:-1],budget=0)) and (x:=simple_red(p[:-1],v.answer)):
            return next_epsilon(x,h)
    if letter_kind(p[-1]) in ('root','clear','low'):
        if (v:=normalize(p[:-1],budget=0)) and (x:=simple_red(p[:-1],v.answer)):
            return times_power(x,diagonal(h,1)) if p[-1][0] else x
    if unary(p):
        from free_peak import block
        from free_words import EMPTY,selected
        old,_,_=block(p,1,(-2,1),EMPTY)
        return pad(selected(old,lambda t:t[0]==-2,1),h)
    if marked(p) and h==2:
        from segments import colour_two
        return colour_two(p).counts[-1]
    if h==2 and (a:=free_signal.visible(p,frozenset({1}))):
        return a
    if h>=2 and (a:=free_signal.scanned(p,{1})):
        return a
    if h==2:
        q=free_silent.prune(p)
        if q!=p and (a:=normalize(q,budget=0)):
            return simple_red(q,a.answer)
    def read(q):
        if r:=normalize(q,budget=0):
            return r.answer
    if h==2:
        for b in range(3,len(p)):
            if free_port_word.split(p,b) is not None and (m:=read(p[:b-1])):
                if a:=free_port_word.red(p,b,simple_red(p[:b-1],m)):
                    return a
            if free_port_marks.program(p,b) is not None and (m:=read(p[:b-1])):
                if a:=free_port_marks.red(p,b,simple_red(p[:b-1],m)):
                    return a
            if free_port_cross.suffix(p,b) and (m:=read(p[:b-1])):
                if a:=free_port_cross.red(p,b,simple_red(p[:b-1],m)):
                    return a
            if free_anchored.accepts(p,b) and (m:=read(p[:b-1])):
                if a:=free_anchored.red(p,b,simple_red(p[:b-1],m)):
                    return a
            if free_projective.accepts(p,b) and (m:=read(p[:b-1])):
                if a:=free_projective.red(p,b,simple_red(p[:b-1],m)):
                    return a
            if p[b-1]==(1,1) and free_elevate.inner(p,b) and (m:=read(p[:b-1])):
                if a:=free_root_band.red(p,b,simple_red(p[:b-1],m)):
                    return a
                if a:=free_elevate.red(p,b,simple_red(p[:b-1],m)):
                    return a
                if a:=free_stratum.red(p,b,simple_red(p[:b-1],m)):
                    return a
                if a:=free_elevate_late.red(p,b,simple_red(p[:b-1],m)):
                    return a
                if a:=free_elevate_critical.red(p,b,simple_red(p[:b-1],m)):
                    return a
    if h==2 and (pair:=free_weighted.solve(p,read)):
        assert pair[0]==n
        return pair[1]
    for (a,x),z in free_triple.routes(p,read,simple_red):
        assert a==n
        return x
    for ans,z in free_jword.routes(p,read,simple_red):
        assert ans.rank==n
        return ans.red
    for a,x,b in free_passive.routes(p,read,simple_red):
        assert a==n
        if x:
            return x
    for (a,x),b in free_signal.routes(p,read,simple_red):
        assert a==n,(p,b,a,n)
        return x
    for (a,x),b in free_exterior.routes(p,read,simple_red):
        assert a==n
        if x:
            return x
    for a,t in free_fixed.routes(p,read,simple_red):
        assert a==n
        return a
    if h==2:
        from free_projection import projection
        if z:=projection(p,(1,)):return z
        if (prev:=normalize(p[:-1],budget=0)) and (x:=simple_red(p[:-1],prev.answer)):
            if a:=free_threshold.step(p,x,projection):
                if a.answer:return a.answer
    if h>=2:return free_threshold.red(p)
    return None


def star_value(p: Row, n: Row, loop: bool, red: Row | None = None) -> Row | None:
    h=len(p[0])
    if red is None:
        red=simple_red(p,n)
    if red is None:
        if n>=pad(diagonal(2,2),h):
            return None
        red=diagonal(h,1)
    e=next_epsilon(red,h)
    if loop:
        # Its last column is G=(1,1). Repeating it gives the next limit
        # of successive epsilon numbers.
        e=marked_nf(e+((len(e),)+(0,)*(h-1),))
    return times(n,e)


def unit_loop(p: Row) -> Column | None:
    m,u=last(p)
    if not m or u!=len(p)-1 or any(x>=u for x in p[-1][:m-1]):
        return
    return p[-1][:m-1]+p[u-1][m-1:]


def single_top_targets(p: Row) -> bool:
    """All nonzero top targets are absent in lower rows."""
    return not ({c[-1] for c in p if c[-1]} & {a for c in p for a in c[:-1]})


def epsilon_chain(p: Row) -> bool:
    """All children can be reduced to one row; their low chains are unbounded."""
    if len(p)<2 or len(p[0])!=2:
        return False
    c=p[-1]
    if c!=(len(p)-1,)*2:
        return False
    # Each copy is (previous seam, old high parent). No high target is
    # added after the original prefix, and the seam is later than all of them.
    return single_top_targets(p[:-1])


def read_prefix(p):
    if v:=normalize(p,budget=0):
        return v.answer,simple_red(p,v.answer)


def normalize(p: Row, *, budget=3, margin=None) -> Result | None:
    h0=validate(p)
    retry = margin is None and h0==2 and len(p)<=6 and budget>=3
    paths = margin is None and h0==3 and len(p)==4 and budget>=3
    if margin is None:
        margin=0
    if budget<0 or margin<0:
        raise ValueError('negative search budget or width margin')
    seen=set()
    initial_width=len(p)+margin

    @lru_cache(None)
    def visit(p: Row, spare: int) -> Result | None:
        if (p,spare) in seen:
            return
        seen.add((p,spare))
        if not p:
            return Result((),('empty',))
        h=len(p[0])
        def sized(q,rule):
            if (v:=visit(q,spare)):
                return Result(pad(v.answer,h),(rule,)+v.proof)
        def route(q,rule):
            if (v:=visit(q,spare)):
                return v.by(rule)
        if unary(p):
            return Result(peak_nf(p),('unary',))
        if marked(p):
            return Result(marked_nf(p),('marked',))
        if h==2 and (a:=free_visible.solve(p)):
            return Result(a,('visible',))
        if h==2 and len(p)>8 and (a:=free_peel.quick(p)):
            return Result(a,('interval-peel',))
        if fan(p):
            return Result(fan_solve(p).n,('fan',))
        if h==2 and (v:=free_dual.solve(p)):
            return Result(v,('two-high-targets',))
        if h==2 and (v:=free_band.solve(p)):
            return Result(v,('flat-layers',))
        if h==2 and (v:=free_below.normalize(p)):
            return Result(v,('below-epsilon-zero',))
        if h==2 and p[-1][1] and free_decide.compare(p)==0:
            return Result(diagonal(2,2),('equal-epsilon-zero',))
        if h==2 and (v:=free_cutoff.normalize(p)):
            first = ((0,0),(1,1),(2,1))
            tag = 'zeta' if v < first else 'at-zeta' if v == first else 'below-zeta-omega'
            return Result(v,(tag,))
        if h==2 and (v:=free_terminal.solve(p)):
            return Result(v,('terminal-return',))
        if h==2 and (v:=free_projective_terminal.solve(p)):
            return Result(v,('projective-terminal',))
        if h>=2 and (c:=free_deferred.solve(p)):
            return Result(marked_nf(c),('deferred-low',))
        if h>=2 and (v:=free_terminal_cut.solve(p,read_prefix)):
            return Result(v.n,(f'terminal-cut({v.s},{v.test})',))
        if h==2 and (v:=free_fan_cut.solve(p,read_prefix)):
            return Result(v.n,('fan-cut',))
        if h==2 and (v:=free_passive_series.solve(p,read_prefix)):
            return Result(v.n,('passive-series',))
        if h==2 and (v:=free_double_return.solve(p)):
            return Result(v,('double-return',))
        if h==2 and (v:=free_packet_return.solve(p)):
            return Result(v.n,(f'packet-return({v.rule})',))
        if h==2 and (v:=free_stable_period.solve(p,read_prefix)):
            return Result(v,('stable-period',))
        if h==2 and (v:=free_low_prefix.auto(p)):
            return Result(v[0],(v[2],))
        if h==2 and (v:=free_low_layers.auto(p)):
            return Result(v,('low-layers',))
        if h==2 and (v:=free_port_word.solve(p)):
            return Result(v.n,('port-word',))
        if h==2 and (v:=free_port_marks.solve(p)):
            return Result(v.n,('port-marks',))
        if h==2 and (v:=free_port_cross.solve(p)):
            return Result(v.n,('port-cross',))
        if h==2 and (v:=free_anchored.solve(p)):
            return Result(v.n,('anchored',))
        if h==2 and (v:=free_projective.direct(p)):
            return Result(v.n,('projective',))
        if h==2 and (v:=free_projective.solve(p)):
            return Result(v.n,('projective-open',))
        if h==2 and (v:=free_flat_limit.solve(p,read_prefix)):
            return Result(v[0],('flat-limit',))
        if h==2 and (v:=free_flat_replay.solve(p,read_prefix)):
            return Result(v[0],('flat-replay',))
        if h==2 and (v:=free_port_limit.solve(p,read_prefix)):
            return Result(v[0],('port-limit',))
        if h==2 and (q:=free_period_root.complete(p)):
            if v:=route(q,'period-root'):
                return v
        if h==2 and (v:=free_transfer.quick(p)):
            return Result(v[0],(f'first-colour({v[1].b},{v[1].e})',))
        if h==2 and (v:=free_after_mark.auto(p)):
            return Result(v.n,('after-first-mark',))
        if h==2 and (v:=free_delayed_root.auto(p)):
            return Result(v.n,('delayed-root',))
        if h==2 and (v:=free_root_bound.auto(p)):
            return Result(v.n,('root-bound',))
        if h==2 and (v:=free_twin.auto(p)):
            return Result(v.n,('three-high-targets',))
        if h==2 and (v:=free_indirect.auto(p)):
            return Result(v.n,('indirect-low-returns',))
        if h==2 and (v:=free_separate.solve(p)):
            return Result(v,('separate',))
        if h==2 and (v:=free_absorb.solve(p)):
            return Result(v,('epsilon-absorb',))
        if free_lift.domain(p):
            return Result(free_lift.solve(p).n,('fan-limit',))
        if h==3 and (a:=free_jstack.solve(p)):
            return Result(a,('J-forest',))
        if h==3 and (a:=free_jlayers.solve(p)):
            return Result(a,('J-layers',))
        if h==3 and (a:=free_cone.limit(p)):
            return Result(a,('middle-chain-limit',))
        if h==3 and (a:=free_shield.translate(p)):
            return Result(marked_nf(a),('shield',))
        if h==3 and (a:=free_third.upper(p)):
            return Result(marked_nf(a),('third-raise',))
        if h==3 and (a:=free_cone.reduce(p)):
            return Result(marked_nf(a),('split-third',))
        if h>2 and (a:=free_alternating.solve(p)):
            return Result(a,('alternating-zeta',))
        if h==2 and (a:=free_peel.solve(p)):
            return Result(a,('interval-peel',))
        if h==2 and (a:=free_open.solve(p)):
            return Result(a,('open-fan',))
        if h==2 and (a:=free_open_balanced.solve(p)):
            return Result(a,('open-balanced',))
        if h==2 and (a:=free_open_nested.solve(p)):
            return Result(a,('open-nested',))
        if h==2 and (a:=free_positive.solve(p)):
            return Result(a,('whole-prefix',))
        if h==2 and (a:=free_outer_lift.solve(p)):
            return Result(a,('opened-limit',))
        if h==2 and (v:=free_pulses.solve(p)):
            return Result(v.n,('closed-fans',))
        if h==2 and (v:=free_loose.solve(p)):
            return Result(v,('loose-layers',))
        if h==2 and (v:=free_primed.solve(p)):
            return Result(v,('primed-layers',))
        if h==2 and (v:=free_single.solve(p)):
            return Result(v,('single-low',))
        if h==2 and (v:=free_major.solve(p)):
            return Result(v,('major-head',))
        if h==2 and (v:=free_replay.solve(p)):
            return Result(v.n,('high-replay',))
        if h==2 and (v:=free_levels.solve(p)):
            return Result(v.n,('exterior-levels',))
        if h==2 and (v:=free_port.solve(p)):
            return Result(v.n,('rooted-tail',))
        if h==2 and (v:=free_flat.solve(p)):
            return Result(v.n,('flat',))
        if h==2 and (v:=free_single_length.solve(p)):
            return Result(v.n,('single-length',))
        if h==2 and (v:=free_stable.solve(p)):
            return Result(v,('fixed-pulses',))
        if h==2 and (v:=free_late.solve(p)):
            return Result(v,('late-pulse',))
        if h==2 and (v:=free_critical.solve(p)):
            return Result(v,('critical-pulse',))
        if h==2 and (v:=free_flexible.tree(p)):
            return Result(v.n,('layered-packets',))
        if h==2 and (v:=free_forest.value(p)):
            return Result(v.n,('forest',))
        if peak(p):
            return Result(peak_nf(p),('peak',))
        if (a:=free_cap.diagonal_cap(p)):
            return Result(a,('merged-diagonal',))
        if h>2 and (a:=free_adjacent.cap(p)):
            return Result(a,('private-diagonal',))
        if (a:=free_ladder.value(p)):
            return Result(a,('double-units',))
        if h>2 and (a:=free_ladder.limit(p) or free_ladder.reset(p)):
            return Result(a,('double-period',))
        if h>2 and (q:=free_ladder.low_chain(p)) and (v:=sized(q,'constant-low')):
            return v
        if (a:=free_rise.solve(p)):
            return Result(a,('periodic-chain',))
        if epsilon_chain(p):
            return Result(diagonal(2,2),('low-chain-limit',))
        if free_bridge.diagonal_limit(p):
            return Result(diagonal(2,3),('diagonal-limit',))
        q=compact_rows(p)
        if q!=p and (v:=sized(q,'empty-rows')):
            return v
        q=compress(p)
        if q!=p and (v:=route(q,'row-certificate')):
            return v
        q=free_cap.shadows(p)
        if q!=p and (v:=route(q,'inherit-low')):
            return v
        for q,s in free_split.options(p):
            if (v:=sized(q,f'split({s})')):
                return v
        if h>2:
            for q,s in free_overlap.options(p):
                if (v:=sized(q,f'overlap({s})')):
                    return v
            for q,s in free_endpoint.options(p):
                if (v:=sized(q,f'endpoint({s})')):
                    return v
            q=free_frag.compress(p)
            if len(q[0])<h and (v:=sized(q,'fragments')):
                return v
        if h>2 and (q:=free_adjacent.lower(p)) and (v:=sized(q,'private-high')):
            return v
        if h>2 and (sites:=free_adjacent.possible(p)):
            r=free_adjacent.replace(p,sites)
            for q,s in free_overlap.options(r):
                if (v:=sized(q,f'adjacent-overlap({s})')):
                    return v
        if (q:=scan_nf(p)) is not None:
            return Result(q,('scan',))
        if (pair:=local_solve(p)):
            return Result(pair.rank,('local',))
        q=free_surround.fill(p)
        if q!=p and (v:=route(q,'fan-fill')):
            return v
        if h==2:
            q=free_positive.fill(p)
            if q!=p and (v:=route(q,'colour-fill')):
                return v
        q=complete(p)
        if q!=p and (v:=route(q,'fill')):
            return v
        q=reduce(p)
        if q!=p and (v:=route(q,'redundant')):
            return v
        q=free_bounds.promote(p)
        if q!=p and (v:=route(q,'promote')):
            return v
        q=free_silent.reduce(p)
        if q!=p and (v:=route(q,'short-detour')):
            return v
        q=free_bridge.bridge(p)
        if q!=p and (v:=route(q,'bridge')):
            return v
        if (j:=detached(p))>0:
            a,b=p[:j],tuple(tuple(x-j if x else 0 for x in c) for c in p[j:])
            if (x:=visit(a,spare)) and (y:=visit(b,spare)):
                return Result(plus(x.answer,y.answer),('sum',)+x.proof+y.proof)
        def read(q):
            t=visit(q,spare)
            return t.answer if t else None
        if part:=free_frontier.join(p,read):
            a,b,u=part
            return Result(a,(f'prefix-window({b},{u})',))
        if h==2 and free_activity.last(p)==len(p) and (n:=read(p[:-1])):
            if z:=free_small.solve(p,n,simple_red(p[:-1],n)):
                return Result(z[0],(f'opening({z[2]})',))
        if h>2 and control(p[-1])>1:
            def term_rank(q):
                if len(q)<len(p):return read(q)
                if spare and (t:=visit(q,spare-1)):return t.answer
            if period:=free_eventual.solve(p,term_rank):
                a,d=period
                return Result(a,(f'constant-tail({d})',))
        if h==2:
            if v:=free_root_band.solve(p):
                return Result(v.n,('flat-root',))
            if v:=free_elevate.solve(p,read=read):
                return Result(v.n,('elevated-root',))
            if v:=free_stratum.solve(p):
                return Result(v.n,('large-inner-head',))
            if v:=free_elevate_late.solve(p):
                return Result(v.n,('after-inner-head',))
            if v:=free_elevate_critical.solve(p):
                return Result(v.n,('critical-inner-head',))
            if v:=free_repeat_root.solve(p):
                return Result(v.n,('repeat-root',))
            if v:=free_marker.solve(p):
                return Result(v.n,('root-marker',))
            if v:=free_absorb.passive(p,2,None,read):
                return Result(v,('passive-tail',))
            if v:=free_flow_length.solve(p,2,None,read):
                return Result(v,('flow-length',))
            if (pair:=free_weighted.solve(p,read)):
                return Result(pair[0],('weighted-packets',))
            def block_state(q):
                if a:=free_flexible.tree(q):
                    return a
                length=read(q)
                if length and (x:=simple_red(q,length)):
                    from arithmetic import log_head
                    from free_fan_length import State
                    if m:=read(q[:free_activity.last(q)]):
                        return State(length,x,log_head(m))
            if v:=free_marker.passive(p,block_state):
                return Result(v.n,('marker-tail',))
            if v:=free_flexible.solve(p,block_state):
                return Result(v.n,('mixed-packets',))
            if (b:=free_replay.split(p)):
                if b>2 and (n:=read(p[:b-1])):
                    if v:=free_replay.solve(p,n,simple_red(p[:b-1],n)):
                        return Result(v.n,(f'high-replay({b})',))
                if (n:=read(p[:-1])) and (v:=free_replay.low(p,n,simple_red(p[:-1],n))):
                    return Result(v.n,(f'low-replay({b})',))
            b=p[-1][1]
            if free_surround.gate(p,b,len(p)) and (n:=read(p[:b-1])):
                if hit:=free_surround.finish(p,n,simple_red(p[:b-1],n)):
                    return Result(hit[0],(f'fan-gate({b})',))
            for b in range(3,len(p)):
                if all(c[0] for c in p[1:]) and (p[b-1]==(1,1)) and (n:=read(p[:b-1])):
                    if a:=free_open.solve(p,b,n):
                        return Result(a,(f'open-fan({b})',))
                    if a:=free_open_balanced.solve(p,b,n):
                        return Result(a,(f'open-balanced({b})',))
                    if a:=free_open_nested.solve(p,b,n):
                        return Result(a,(f'open-nested({b})',))
                if max(p[b-1])<=1 and (n:=read(p[:b-1])):
                    if free_band.flat(p,b) and (s:=block_state(p[:b-1])):
                        return Result(free_band.extend(p,b,s).n,(f'flat-layer({b})',))
                    if a:=free_separate.low(p,b,n):
                        return Result(a,(f'separate({b})',))
                    x=simple_red(p[:b-1],n)
                    if v:=free_port_word.solve(p,b,n,x):
                        return Result(v.n,(f'port-word({b})',))
                    if v:=free_port_marks.solve(p,b,n,x):
                        return Result(v.n,(f'port-marks({b})',))
                    if v:=free_port_cross.solve(p,b,n,x):
                        return Result(v.n,(f'port-cross({b})',))
                    if v:=free_anchored.solve(p,b,n,x):
                        return Result(v.n,(f'anchored({b})',))
                    if v:=free_projective.solve(p,b,n,x):
                        return Result(v.n,(f'projective-open({b})',))
                    if free_elevate.inner(p,b) and (s:=block_state(p[:b-1])):
                        if v:=free_root_band.solve(p,b,s):
                            return Result(v.n,(f'flat-root({b})',))
                    if v:=free_elevate.solve(p,b,n,x,read):
                        return Result(v.n,(f'elevated-root({b})',))
                    if v:=free_stratum.solve(p,b,n,x):
                        return Result(v.n,(f'large-inner-head({b})',))
                    if v:=free_elevate_late.solve(p,b,n,x):
                        return Result(v.n,(f'after-inner-head({b})',))
                    if v:=free_elevate_critical.solve(p,b,n,x):
                        return Result(v.n,(f'critical-inner-head({b})',))
                    if v:=free_repeat_root.solve(p,b,n,x):
                        return Result(v.n,(f'repeat-root({b})',))
                    if free_elevate.inner(p,b) and (s:=block_state(p[:b-1])):
                        if v:=free_marker.solve(p,b,s):
                            return Result(v.n,(f'root-marker({b})',))
                    if a:=free_absorb.solve(p,b,n,x):
                        return Result(a,(f'epsilon-absorb({b})',))
                    if a:=free_absorb.passive(p,b,x,read):
                        return Result(a,(f'passive-tail({b})',))
                    if a:=free_flow_length.solve(p,b,x,read):
                        return Result(a,(f'flow-length({b})',))
                    if a:=free_positive.solve(p,b,n,x):
                        return Result(a,(f'whole-prefix({b})',))
                    if a:=free_outer_lift.solve(p,b,n,x):
                        return Result(a,(f'opened-limit({b})',))
                    if a:=free_major.solve(p,b,n,x):
                        return Result(a,(f'major-head({b})',))
                    if a:=free_stable.solve(p,b,n,x):
                        return Result(a,(f'fixed-pulses({b})',))
                    if a:=free_late.solve(p,b,n,x):
                        return Result(a,(f'late-pulse({b})',))
                    if a:=free_critical.solve(p,b,n,x):
                        return Result(a,(f'critical-pulse({b})',))
                    if a:=free_levels.solve(p,b,n,x):
                        return Result(a.n,(f'exterior-levels({b})',))
                    if a:=free_pulses.solve(p,b,n,x):
                        return Result(a.n,(f'closed-fans({b})',))
                if p[b-1] in ((1,0),(1,1)) and all(f>=b for f,g in p[b:]) and (n:=read(p[:b-1])):
                    if v:=free_single.solve(p,b,n,simple_red(p[:b-1],n)):
                        return Result(v,(f'single-low({b})',))
                if free_single_length.domain(p,b) and (n:=read(p[:b-1])):
                    if v:=free_single_length.solve(p,b,n,simple_red(p[:b-1],n)):
                        return Result(v.n,(f'single-length({b})',))
                if p[b-1][0]<=1 and p[b-1][1]<=1 and free_port.local(p,b) and (n:=read(p[:b-1])):
                    if v:=free_port.solve(p,b,n,simple_red(p[:b-1],n)):
                        return Result(v.n,(f'rooted-tail({b})',))
                if p[b-1][0]<=1 and p[b-1][1]<=1 and free_loose.same(p,b) and (n:=read(p[:b-1])):
                    if v:=free_loose.solve(p,b,n,simple_red(p[:b-1],n)):
                        return Result(v,(f'loose-layers({b})',))
                if p[b-1][0]<=1 and p[b-1][1]<=1 and free_primed.equal(p,b) and (n:=read(p[:b-1])):
                    if v:=free_primed.solve(p,b,n,simple_red(p[:b-1],n)):
                        return Result(v,(f'primed-layers({b})',))
                t=free_forest.tree(p,b)
                if t and (n:=read(p[:b-1])):
                    x=simple_red(p[:b-1],n)
                    if v:=free_flat.solve(p,b,n,x):
                        return Result(v.n,(f'flat({b})',))
                    if v:=free_forest.value(p,b,n,x):
                        return Result(v.n,(f'forest({b})',))
        for (value,x),z in free_triple.routes(p,read,simple_red):
            label='omega' if z.k is None else str(z.k)
            return Result(value,(f'triple({z.b},{label})',))
        for ans,z in free_jword.routes(p,read,simple_red):
            label='J-replay' if z.replay else 'J-word'
            return Result(ans.rank,(f'{label}({z.root},{z.first})',))
        for value,x,b in free_passive.routes(p,read,simple_red):
            return Result(value,(f'passive({b})',))
        for (value,x),b in free_signal.routes(p,read,simple_red):
            return Result(value,(f'signals({b})',))
        for (value,x),b in free_exterior.routes(p,read,simple_red):
            return Result(value,(f'exterior({b})',))
        for value,b in free_fixed.routes(p,read,simple_red):
            return Result(value,(f'epsilon-fixed({b})',))
        for j,q in free_ladder.absorb(p):
            from arithmetic import log_head
            if (a:=read(q)) and log_head(a)==a:
                return Result(a,(f'low-absorb({j})',))
        for value,reason in free_splice.routes(p,read):
            return Result(value,(reason,))
        m,u=last(p)
        plain=letter_kind(p[-1])
        loop=unit_loop(p)
        repeat=letter_kind(loop) if loop else None
        if (plain or repeat) and (v:=visit(p[:-1],spare)):
            kind=plain or repeat
            n=v.answer
            one=diagonal(h,1)
            w=pad(diagonal(1,2),h)
            if kind=='root':
                ans=plus(n,one if plain else w)
            elif kind=='star':
                ans=star_value(p[:-1],n,not plain)
            else:
                ans=times_power(n,one if plain else w)
            if ans is not None:
                return Result(ans,(('append-' if plain else 'repeat-')+kind,)+v.proof)
        typ=free_period.limit_kind(free_period.pattern(p))
        if typ and (v:=visit(p[:-1],spare)):
            ans=(star_value(p[:-1],v.answer,True) if typ=='star' else
                 free_period.simple(v.answer,typ))
            if ans is not None:
                return Result(ans,('period-'+typ,)+v.proof)
        if m>1:
            # Same terms: lower the control whenever the removed cells
            # duplicate the inherited head. The highest changed row stays live.
            s=m
            while s>1 and p[-1][s-2]==p[u-1][s-2]:
                s-=1
            q=p[:-1]+(p[-1][:s-1]+(u,)+(0,)*(h-s),)
            if s<m and (v:=route(q,'inherit')):
                return v
        if h>=2 and single_top_targets(p):
            q=bypass(p)
            if q!=p and (v:=sized(compact_rows(q),'bypass-top')):
                return v
        for fun,rule in ((free_cap.shifted_head,'shifted-head'),(free_cap.shadow_stream,'inherit-period')):
            q=fun(p)
            if q and p!=q and (v:=route(q,rule)):
                return v
        for q,s,b in free_split.streams(p):
            if len(q[0])<h and (v:=sized(q,f'split-period({s},{b})')):
                return v
        if (s:=cycle_solve(p)):
            return Result(s.answer,(f'{s.reason}({s.turns})',))
        if (bounds:=free_bridge.interval(p)):
            if (x:=visit(bounds[0],spare)) and (y:=visit(bounds[1],spare)):
                if x.answer==y.answer:
                    return Result(x.answer,('bracket',)+x.proof+y.proof)
        # Every subsequent call that increases the working table has a
        # smaller budget. It is safe to search, but lack of a route is unknown.
        if spare:
            if h==2 and len(p)<=initial_width:
                def core(q):
                    if t:=visit(q,0):
                        return t.answer
                for n,pair in free_transfer.routes(p,core,simple_red):
                    return Result(n,(f'first-colour({pair.b},{pair.e})',))
            if len(p)<=initial_width and h>=2:
                safe_bot=marked_nf(free_envelope.floor(p))
                safe_top=marked_nf(free_bounds.closure(p))
                assert safe_bot<=safe_top,(p,safe_bot,safe_top)
                if safe_bot==safe_top:
                    return Result(safe_bot,('envelope',))
                # Try the new upper bounds before enlarging either endpoint.
                highs = {}
                for q,flags in free_demote.choices(p):
                    if t:=visit(q,0):
                        highs[t.answer]=(f'demote{flags}',)+t.proof
                if highs:
                    top=min(highs)
                    assert safe_bot<=top,(p,safe_bot,top,highs[top])
                    if safe_bot==top:
                        return Result(top,('bounds','floor','upper')+highs[top])
                    for gen,kind in LOWER_MOVES:
                        for q,j,r in gen(p):
                            if t:=visit(q,0):
                                assert t.answer<=top,(p,q,t,top,highs[top])
                                if t.answer==top:
                                    steps=('bounds',f'{kind}({j},{r})')+t.proof
                                    return Result(top,steps+('upper',)+highs[top])
            paths=[]
            if len(p)<=initial_width and h>=2:
                if (q:=free_period_tail.shorten(p)):
                    paths.append((q,'period-tail'))
                q=free_frag.compress(p)
                if q!=p and len(q[0])==h:
                    paths.append((q,'fragments'))
            if m>1 and p[-1][m-2]<u:
                paths.append((restart(p),'restart'))
            paths.extend((window(p,a,b,j),f'window({a},{b},{j})') for a,b,j in windows(p))
            paths.extend(private_options(p))
            paths.extend(free_rotate.private(p))
            for j in free_splice.screens(p):
                found=visit(free_splice.clear(p,j),spare-1)
                if found:
                    return found.by(f'screen({j})')
            if h>=2:
                q=bypass(p)
                if q!=p:
                    paths.append((q,'bypass'))
                paths.extend((Box(p,a,b).result(),f'box({a},{b})')
                             for a,b in ranges(p) if b>a)
            for q,rule in paths:
                if (v:=visit(q,spare-1)):
                    return v.by(rule)
            if len(p)<=initial_width and h>=2:
                for q,(a,b) in free_duplicate.folds(p):
                    if v:=visit(q,spare-1):
                        return v.by(f'fold({a},{b})')
                # Try one additional copy. Each copy can itself create the
                # same option, so only read the endpoint with core rules.
                for q,(a,b) in free_duplicate.copies(p):
                    if v:=visit(q,0):
                        return v.by(f'duplicate({a},{b})')
                # A higher incoming edge may overwrite the selected control.
                # In that case the same replacement gives only an upper bound.
                for z in free_upper_box.boxes(p) if len(p)+2<=initial_width else ():
                    q=z.result()
                    if len(q)>initial_width:
                        continue
                    if not z.exposed():
                        if v:=visit(q,spare-1):
                            return v.by(f'box-row({z.a},{z.b},{z.r})')
                    elif v:=visit(q,0):
                        label=(f'box-upper({z.a},{z.b},{z.r})',)+v.proof
                        highs[v.answer]=label
                        assert safe_bot<=v.answer,(p,q,safe_bot,v)
                        if safe_bot==v.answer:
                            return Result(safe_bot,('bounds','floor','upper')+label)
            if len(p)<=initial_width and h>=2:
                # For a fixed row number try a direct deletion and a shortcut.
                # An upper endpoint is enough once it matches any proved lower.
                below={safe_bot:('floor',)}
                if len(p)+2<=initial_width:
                    for w in free_upper_box.windows(p):
                        q=w.result()
                        if len(q)>initial_width:
                            continue
                        kind=w.relation()
                        rule=f'window-{kind}({w.a},{w.b},{w.r},{w.j})'
                        if kind=='equal':
                            if v:=visit(q,spare-1):
                                return v.by(rule)
                        elif v:=visit(q,0):
                            ends=below if kind=='lower' else highs
                            ends[v.answer]=(rule,)+v.proof
                for gen,kind in LOWER_MOVES:
                    for q,j,r in gen(p):
                        if t:=visit(q,0):
                            below[t.answer]=(f'{kind}({j},{r})',)+t.proof
                if below:
                    bot=max(below)
                    def uppers():
                        yield safe_top,('marked-closure',)
                        yield from highs.items()
                        for q,j,r in free_bounds.raise_one(p):
                            if v:=visit(q,0):
                                yield v.answer,(f'raise({j},{r})',)+v.proof
                        for q,j,r in free_bounds.raise_top(p):
                            if v:=visit(q,0):
                                yield v.answer,(f'raise-top({j},{r})',)+v.proof
                        for q,j,(r,b) in free_guard.raise_inner(p):
                            if v:=visit(q,0):
                                yield v.answer,(f'raise-guard({j},{r},{b})',)+v.proof
                    for top,label in uppers():
                        assert bot<=top,(p,bot,top,below[bot],label)
                        if bot==top:
                            return Result(top,('bounds',)+below[bot]+('upper',)+label)
                if m>1:
                    # The first turn can expose a permanent bridge at its seam.
                    # Test the interval again, with zero budget at both ends.
                    has_reset=p[-1][m-2]<u
                    form=restart(p) if has_reset else turn(p)
                    rule='restart' if has_reset else 'turn'
                    top=marked_nf(free_bounds.closure(form))
                    bot=marked_nf(free_envelope.floor(form))
                    assert bot<=top,(p,form,bot,top)
                    if bot==top:
                        return Result(top,(rule,'envelope'))
                    for gen,kind in LOWER_MOVES:
                        for q,j,r in gen(form):
                            if v:=visit(q,0):
                                assert v.answer<=top,(p,form,q,v,top)
                                if v.answer==top:
                                    path=(rule,'bounds',f'{kind}({j},{r})')+v.proof
                                    return Result(top,path+('upper','marked-closure'))
        return None

    result=visit(p,budget)
    if result is None and retry:
        # The short two-row census needs a few wider intermediate tables.
        # Try the less expensive options before increasing the search depth.
        for b,m in ((1,4),(2,4),(budget,4)):
            if r:=normalize(p,budget=b,margin=m):
                return r.by(f'widen({b},{m})')
    if result is None and paths:
        # The optional path index contains comparisons and search parameters.
        # Both endpoints are recomputed with explicit margins to avoid cycles.
        from free_chain import replay
        result=replay(p)
    if result is not None:
        assert standard(result.answer)
        assert not p or len(p[0])==len(result.answer[0])
    return result


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--budget',type=int,default=3)
    cli.add_argument('--margin',type=int,
                     help='extra columns for intermediate tables (specifying this disables automatic widening and saved comparison paths)')
    cli.add_argument('--trace',action='store_true')
    a=cli.parse_args()
    try:
        v=normalize(parse(' '.join(a.columns)),budget=a.budget,margin=a.margin)
        if not v:
            print('UNKNOWN')
        else:
            print(matrix_text(v.answer))
            if a.trace:
                print(' -> '.join(v.proof))
    except ValueError as err:
        cli.error(str(err))
