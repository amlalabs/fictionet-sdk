import IpRustDispatch6

/-! # The Fragment header's Parameter Problems (RFC 8200 4.5)

Three rows of `IpSpec.Receive6` at a Fragment header end the walk with an
ICMPv6 Parameter Problem (`problem6`, RFC 4443 3.4), each one the only
result the spec allows there:

* `fragment6_unaligned`: M set and a length not a multiple of 8 octets,
  code 0 pointing to the Payload Length (`Receive6.unaligned`).
* `fragment6_tooLong`: the reassembled Payload Length would pass 65,535
  octets, code 0 pointing to the Fragment Offset (`Receive6.tooLong`).
* `fragment6_headless`: a first fragment without the headers through the
  upper-layer header, code 3, pointer zero (`Receive6.headless`).

Each takes `small : released.count.val < 2`, `problem6_spec`'s premise: at
most one completed reassembly is on the way. The nested case (two) is the
`lend`/`settle` case of the same call.

* `walk6_reported`: the walk ends from `m1` in the one spec result `mid`,
  and the engine took what `problem6_spec`'s form says: a fitting drain of
  `mid` related to the engine after, or the engine unchanged while a drain
  exists and none fits. The whole packet is a `LowerStep` (accepted, or
  `Admitted.congested`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Fragment6Problems

variable {B : Type} (bytes : B → List U8)

/-- The walk of `.packet6 p0 lm` ends from `m1` in `mid`, the only result
the spec allows from where it stands. With a fitting drain of `mid` related
to the engine after, the packet is accepted; with the engine unchanged while
a drain of `mid` exists and none fits, it is the congested case. -/
theorem walk6_reported {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {m m1 mid : IpSpec.Machine} {p0 p : List UInt8} {lm : Bool} {at_ : receive6.Walking}
    (rel : Rel bytes s m)
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 p at_)
    (here : ReceiveAt (conf s.config Q S F H) m1 p at_ mid)
    (unique : ∀ mid', ReceiveAt (conf s.config Q S F H) m1 p at_ mid' → mid' = mid)
    (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (out : (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after) ∨
      (s' = s ∧ (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after) ∧
        ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
          after.Fits (conf s.config Q S F H))) :
    LowerStep bytes s m (.packet6 p0 lm) s' := by
  refine ⟨cfg', hs, ?_⟩
  rcases out with ⟨after, drain, fits, rel'⟩ | ⟨rfl, ⟨after, drain⟩, none⟩
  · exact ⟨after, .accept (.packet6 m mid after p0 lm w.wf w.addressed (w.into mid here) drain)
      fits, rel'⟩
  · refine ⟨m, .congested trivial
      ⟨after, .packet6 m mid after p0 lm w.wf w.addressed (w.into mid here) drain⟩ ?_, rel⟩
    rintro ⟨after', tr, fits'⟩
    cases tr with
    | malformed6 _ _ bad => exact bad w.wf
    | misaddressed6 _ _ _ bad => exact bad w.addressed
    | packet6 mid' _ _ _ _ _ receive' drain' =>
      rw [unique mid' (w.back mid' receive')] at drain'
      exact none ⟨after', drain', fits'⟩

theorem piece6_start (p : List UInt8) (limit fp : Nat) :
    (IpSpec.piece6 p limit fp).start = 8 * IpSpec.fragOffset p fp := rfl

/-- `Receive6.unaligned` is the only result at a Fragment header with M set
and a length not a multiple of 8 octets: every other row at a Fragment
header needs the fragment aligned (`tooLong`, `headless`, `Queueable`) or M
clear (`atomic`). -/
theorem receive6_unaligned_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (odd : ¬ IpSpec.Aligned (IpSpec.piece6 p limit fp)) :
    mid = (s.report (IpSpec.mayReport6 cfg p limit lm false)
      (IpSpec.problem6 p limit 0 4)).drop .unaligned (p.take limit) := by
  cases h
  all_goals (try simp_all [IpSpec.Queueable, IpSpec.Aligned, piece6_more])

/-- `Receive6.tooLong` is the only result at an aligned Fragment header
whose packet would pass 65,535 octets of payload. A whole packet (`atomic`)
is never that long: its fragmentable part ends at the packet's end, within
65,535 octets of payload. -/
theorem receive6_tooLong_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (len : (IpSpec.piece6 p limit fp).bytes.length = limit - (fp + 8))
    (small : limit ≤ 40 + 65535) (room : fp + 8 ≤ limit) (f40 : 40 ≤ fp)
    (aligned : IpSpec.Aligned (IpSpec.piece6 p limit fp))
    (long : 65535 < (if IpSpec.fragOffset p fp = 0 then fp - 40 else 0) +
      (IpSpec.piece6 p limit fp).finish) :
    mid = (s.report (IpSpec.mayReport6 cfg p limit lm false)
      (IpSpec.problem6 p limit 0 (fp + 2))).drop .size (p.take limit) := by
  have whole : IpSpec.fragOffset p fp = 0 → False := by
    intro o
    rw [ite_eq_left o, IpSpec.Fragment.finish, len, piece6_start, o] at long
    omega
  cases h
  all_goals (try simp_all [IpSpec.Queueable])
  all_goals (try omega)

/-- `Receive6.headless` is the only result at an aligned first fragment
within 65,535 octets of payload that lacks the headers through the
upper-layer header. -/
theorem receive6_headless_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (aligned : IpSpec.Aligned (IpSpec.piece6 p limit fp))
    (short : (if IpSpec.fragOffset p fp = 0 then fp - 40 else 0) +
      (IpSpec.piece6 p limit fp).finish ≤ 65535)
    (initial : IpSpec.fragOffset p fp = 0) (more : IpSpec.fragMore p fp = true)
    (missing : IpSpec.headersIncluded cfg p limit fp = false) :
    mid = (s.report (IpSpec.mayReport6 cfg p limit lm false)
      (IpSpec.problem6 p limit 3 0)).drop .fragment (p.take limit) := by
  cases h
  all_goals (try simp_all [IpSpec.Queueable])
  all_goals (try omega)

/-- RFC 8200 4.5 (`Receive6.unaligned`): a fragment other than the last whose
length is not a multiple of 8 octets is discarded with a Parameter Problem,
code 0, pointing to the Payload Length; the walk ends there. -/
theorem fragment6_unaligned {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (small : released.count.val < 2)
    (odd : ¬ IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room, inside, lim, f40⟩ := call.sizes
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, front⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside lim f40
  have len := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have a1 : IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0 := by
    unfold IpSpec.Aligned at odd
    rw [piece6_more, len] at odd
    exact ⟨by by_contra c; exact odd (fun h => absurd h c),
      fun e => odd (fun _ => e)⟩
  obtain ⟨r, s', run, cfg', hs, out⟩ := problem6_spec bytes laws s m m1 call.rel packet at_
    0#u8 4#usize false released call.released small (by omega) inside (by simp)
  refine ⟨s', by rw [front, ite_eq_left a1, run, bind_ok]; rfl, ?_⟩
  have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_
      ((m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
        at_.limit.val at_.group false)
        (IpSpec.problem6 (octets (bytes packet)) at_.limit.val 0 4)).drop .unaligned
        ((octets (bytes packet)).take at_.limit.val)) :=
    .unaligned _ _ _ _ _ _ _ _ _ fp.val field.val call.walked odd
  exact walk6_reported bytes call.rel call.walk here
    (fun mid' h => receive6_unaligned_inv h call.walked odd) cfg' hs out

/-- RFC 8200 4.5 (`Receive6.tooLong`): a fragment whose length and offset
would make the reassembled Payload Length pass 65,535 octets is discarded
with a Parameter Problem, code 0, pointing to the Fragment Offset; the walk
ends there. -/
theorem fragment6_tooLong {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (small : released.count.val < 2)
    (aligned : IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (long : 65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then fp.val - 40
      else 0) + (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room, inside, lim, f40⟩ := call.sizes
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, front⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside lim f40
  have len := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have a1 : ¬ (IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rintro ⟨more, odd⟩
    have := aligned (by rw [piece6_more]; exact more)
    rw [len] at this
    exact odd this
  have long' : 65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
      then fp.val - 40 else 0) + finish.val := by rw [finishv]; exact long
  obtain ⟨r, s', run, cfg', hs, out⟩ := problem6_spec bytes laws s m m1 call.rel packet at_
    0#u8 two false released call.released small (by omega) inside (by rw [twov]; omega)
  refine ⟨s', by rw [front, ite_eq_right a1, ite_eq_left long', run, bind_ok]; rfl, ?_⟩
  rw [twov] at out
  have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_
      ((m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
        at_.limit.val at_.group false)
        (IpSpec.problem6 (octets (bytes packet)) at_.limit.val 0 (fp.val + 2))).drop .size
        ((octets (bytes packet)).take at_.limit.val)) :=
    .tooLong _ _ _ _ _ _ _ _ _ fp.val field.val call.walked aligned long
  exact walk6_reported bytes call.rel call.walk here
    (fun mid' h => receive6_tooLong_inv h call.walked len lim room f40 aligned long) cfg' hs out

/-- RFC 8200 4.5 (`Receive6.headless`): a first fragment that does not
include all headers through an upper-layer header is discarded with a
Parameter Problem, code 3, pointer zero; the walk ends there. -/
theorem fragment6_headless {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (small : released.count.val < 2)
    (aligned : IpSpec.Aligned (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (short : (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0 then fp.val - 40 else 0) +
      (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val).finish ≤ 65535)
    (initial : IpSpec.fragOffset (octets (bytes packet)) fp.val = 0)
    (more : IpSpec.fragMore (octets (bytes packet)) fp.val = true)
    (missing : IpSpec.headersIncluded (conf s.config Q S F H) (octets (bytes packet))
      at_.limit.val fp.val = false) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room, inside, lim, f40⟩ := call.sizes
  obtain ⟨sl, two, eight, finish, nh, hv, twov, eightv, finishv, nhv, front⟩ :=
    fragment6_front bytes laws s packet at_ fp field released room inside lim f40
  have len := piece6_length (octets (bytes packet)) at_.limit.val fp.val
    (by rw [octets_length]; exact inside)
  have a1 : ¬ (IpSpec.fragMore (octets (bytes packet)) fp.val = true ∧
      (at_.limit.val - (fp.val + 8)) % 8 ≠ 0) := by
    rintro ⟨more, odd⟩
    have := aligned (by rw [piece6_more]; exact more)
    rw [len] at this
    exact odd this
  have short' : ¬ 65535 < (if IpSpec.fragOffset (octets (bytes packet)) fp.val = 0
      then fp.val - 40 else 0) + finish.val := by rw [finishv]; omega
  have hl : at_.limit.val ≤ sl.val.length := by rw [hv]; exact inside
  obtain ⟨r, s', run, cfg', hs, out⟩ := problem6_spec bytes laws s m m1 call.rel packet at_
    3#u8 0#usize false released call.released small (by omega) inside (by simp)
  refine ⟨s', ?_, ?_⟩
  · rw [front, ite_eq_right a1, ite_eq_right short', ite_eq_left initial, ite_eq_left more,
      headers_included_spec s.config Q S F H sl at_.limit fp hl lim room, hv, missing,
      bind_ok, ite_eq_right (by simp), run, bind_ok]
    rfl
  have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_
      ((m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
        at_.limit.val at_.group false)
        (IpSpec.problem6 (octets (bytes packet)) at_.limit.val 3 0)).drop .fragment
        ((octets (bytes packet)).take at_.limit.val)) :=
    .headless _ _ _ _ _ _ _ _ _ fp.val field.val call.walked aligned short initial more missing
  exact walk6_reported bytes call.rel call.walk here
    (fun mid' h => receive6_headless_inv h call.walked aligned short initial more missing)
    cfg' hs out

end Fragment6Problems

end IpRust

#print axioms IpRust.walk6_reported
#print axioms IpRust.fragment6_unaligned
#print axioms IpRust.fragment6_tooLong
#print axioms IpRust.fragment6_headless
