import FictionetLayerLink
import LinkLayer.Effect.FailDueArp
import LinkLayer.Lemmas.U64
import Library

/-! # `Link::request_header`, the one place proofs read it

`request_header` answers the header of the ARP request that goes next, if
one is ready at the link's time. Before `arp_due` it answers nothing and
changes nothing. Otherwise it first fails the resolutions whose requests
are spent (`Link::fail_due_arp`), then looks for the place whose request
goes now (`Link::wanted`): with one it answers a minimal frame's header;
with none it answers nothing and sets `arp_due` to when the next request
may go (`idleDue`).

`request_header_effect` states a run as `RequestHeaderRun`. It is the only
proof that unfolds `Link.request_header`. `idleDue` is the next request's
time, kept short of the never-deadline once the link's clock reaches it with
no place free. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `u64::MAX - 1`, the latest time a deadline that comes can be. -/
def beforeNever : U64 := core.num.U64.saturating_sub core.num.U64.MAX 1#u64

theorem max_sub_one : core.num.U64.MAX - 1#u64 = ok beforeNever := by
  have one : (1#u64).val = 1 := rfl
  have top := u64_max_val
  have big := u64_max_nat
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by omega))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [beforeNever, Library.u64_saturating_sub_val]
  omega

theorem beforeNever_val : beforeNever.val = U64.max - 1 := by
  rw [beforeNever, Library.u64_saturating_sub_val, u64_max_val]
  rfl

/-- When the next request may go, `wake`, except that a link whose clock
reached `u64::MAX - 1` with no request ever due and no place free looks
again then. -/
def idleDue (wake now : U64) (place count : Usize) : U64 :=
  if ((wake = core.num.U64.MAX) && (now >= beforeNever)) && (place = count) then beforeNever
  else wake

/-- What `request_header` does once the spent resolutions of `s1` failed:
the header of a minimal frame when a request goes at `now`, else nothing,
with `arp_due` set to when to look again. -/
inductive RequestHeaderScan (s1 : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- A request goes: the header of a minimal frame. -/
  | ready {index count : Usize}
      (wanted : Link.wanted mem s1 now = ok index)
      (len : Link.neighbours_len mem s1 = ok count)
      (found : index ≠ count) :
      RequestHeaderScan s1 now (some { len := MIN_FRAME, requested := (), least := 0#usize }) s1
  /-- No request goes: nothing, and `arp_due` set to when the next may go. -/
  | idle {index count : Usize} {next : U64} {place : Usize}
      (wanted : Link.wanted mem s1 now = ok index)
      (len : Link.neighbours_len mem s1 = ok count)
      (missing : index = count)
      (nextArp : Link.next_arp mem s1 = ok next)
      (free : Link.free_place mem s1 now = ok place) :
      RequestHeaderScan s1 now none { s1 with arp_due := idleDue next now place count }

/-- The scan changes nothing but `arp_due`. -/
theorem RequestHeaderScan.frame {s1 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (scan : RequestHeaderScan mem s1 now o s') : s' = { s1 with arp_due := s'.arp_due } := by
  cases scan <;> rfl

/-- A scan that answers a header found a request to go, and changed
nothing. -/
theorem RequestHeaderScan.ready_of_some {s1 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {h : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (scan : RequestHeaderScan mem s1 now (some h) s') :
    s' = s1 ∧ h = { len := MIN_FRAME, requested := (), least := 0#usize } ∧
      ∃ index count, Link.wanted mem s1 now = ok index ∧ Link.neighbours_len mem s1 = ok count ∧
        index ≠ count := by
  cases scan with
  | ready wanted len found => exact ⟨rfl, rfl, _, _, wanted, len, found⟩

/-- The effect relation of `Link::request_header`. -/
inductive RequestHeaderRun (s : Link M A N O N6 R6 D6 Ow OU) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- Before `arp_due`: nothing. -/
  | early (before : s.now < s.arp_due) : RequestHeaderRun s none s
  /-- From `arp_due`: the spent resolutions fail, then the scan. -/
  | scanned {s1 s' : Link M A N O N6 R6 D6 Ow OU}
      {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      (due : ¬ s.now < s.arp_due)
      (fail : Link.fail_due_arp mem s s.now = ok s1)
      (scan : RequestHeaderScan mem s1 s.now o s') :
      RequestHeaderRun s o s'

private theorem due_ite (s1 : Link M A N O N6 R6 D6 Ow OU) (wake now : U64) (place count : Usize) :
    (if ((wake = core.num.U64.MAX) && (now >= beforeNever)) && (place = count)
      then ok ((none : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)),
        { s1 with arp_due := beforeNever })
      else ok (none, { s1 with arp_due := wake })) =
      ok (none, { s1 with arp_due := idleDue wake now place count }) := by
  unfold idleDue
  split <;> rfl

theorem request_header_effect (s : Link M A N O N6 R6 D6 Ow OU)
    (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.request_header mem s = ok (o, s') ↔ RequestHeaderRun mem s o s' := by
  constructor
  · intro h
    unfold Link.request_header at h
    by_cases early : s.now < s.arp_due
    · rw [ite_eq_left early] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .early early
    rw [ite_eq_right early] at h
    obtain ⟨s1, fail, h⟩ := Library.bind_ok_inv h
    obtain ⟨index, wanted, h⟩ := Library.bind_ok_inv h
    obtain ⟨count, len, h⟩ := Library.bind_ok_inv h
    by_cases missing : index = count
    · rw [ite_eq_left missing] at h
      obtain ⟨next, nextArp, h⟩ := Library.bind_ok_inv h
      rw [max_sub_one, Std.bind_ok] at h
      obtain ⟨place, free, h⟩ := Library.bind_ok_inv h
      rw [due_ite] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .scanned early fail (.idle wanted len missing nextArp free)
    · rw [ite_eq_right missing] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .scanned early fail (.ready wanted len missing)
  · intro run
    unfold Link.request_header
    cases run with
    | early before => rw [ite_eq_left before]
    | scanned due fail scan =>
      rw [ite_eq_right due, fail, Std.bind_ok]
      cases scan with
      | ready wanted len found =>
        rw [wanted, Std.bind_ok, len, Std.bind_ok, ite_eq_right found]
      | idle wanted len missing nextArp free =>
        rw [wanted, Std.bind_ok, len, Std.bind_ok, ite_eq_left missing,
          nextArp, Std.bind_ok, max_sub_one, Std.bind_ok, free, Std.bind_ok, due_ite]

/-- The look for a request changes only the places of the neighbours, what is owed upward and when to look again. -/
theorem request_header_frame {s s' : Link M A N O N6 R6 D6 Ow OU}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header mem s = ok (o, s')) :
    s' = { s with
      neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, arp_due := s'.arp_due } := by
  cases (request_header_effect mem s o s').mp run with
  | early => rfl
  | scanned _ fail scan => rw [scan.frame, fail_due_arp_frame mem fail]

end LinkEffect
