import ReceiveBufferProofs
import LinkLayer.Effect.FreedAt
import Library
import LinkLayer.Lemmas.U64

/-! # `Link::request_header`, the one place proofs read it

`request_header` answers the header of the ARP request that goes next, if
one is ready at the link's time. Before `arp_due` it answers nothing and
changes nothing. Otherwise it first fails the resolutions whose requests
are spent (`Link::fail_due_arp`), then looks for the place whose request
goes now (`Link::wanted`): with one it answers a minimal frame's header;
with none it answers nothing and sets `arp_due` to when to look again
(`idleDue`).

`request_header_effect` states a run as `RequestHeaderRun`. It is the only
proof that unfolds `Link.request_header`. `idleWake` is when to look again
from the next request's time; `idleDue` keeps that time short of the
never-deadline once the link's clock reaches it with no place to take. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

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

/-- `t`, short of the never-deadline: `u64::MAX - 1` for `u64::MAX`. -/
def belowNever (t : U64) : U64 := if t = core.num.U64.MAX then beforeNever else t

/-- When to look at ARP requests again when none goes now: `next`, the next
request's time, or earlier the end of the period counted from
`unheld_since` when the link has no IPv4 address and that period runs. -/
def idleWake (s1 : Link M A N O N6 R6 Ow) (next : U64) (live : Bool) : U64 :=
  if (s1.addresses_len = 0#usize) && live then
    lower (belowNever (whenReadyAt s1.unheld_since s1.keep_ms)) next
  else next

/-- `wake`, except that a link whose clock reached `u64::MAX - 1` with no
request ever due and no place free looks again then. -/
def idleDue (wake now : U64) (place count : Usize) : U64 :=
  if ((wake = core.num.U64.MAX) && (now >= beforeNever)) && (place = count) then beforeNever
  else wake

theorem belowNever_lt (t : U64) : (belowNever t).val < U64.max := by
  have big := u64_max_nat
  unfold belowNever
  split
  · rw [beforeNever_val]; omega
  · rename_i h
    have hb := t.hBounds
    have hne : t.val ≠ U64.max := fun e => h (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
    simp only [UScalarTy.numBits] at hb
    omega

theorem lower_le_left (a b : U64) : (lower a b).val ≤ a.val := by
  unfold lower
  split
  · exact le_refl _
  · rename_i h
    have : ¬ a.val < b.val := h
    omega

/-- With no IPv4 address and the period from `unheld_since` running, the
link looks again before the never-deadline. -/
theorem idleWake_held_lt (s1 : Link M A N O N6 R6 Ow) (next : U64)
    (unaddressed : s1.addresses_len = 0#usize) : (idleWake s1 next true).val < U64.max := by
  have cond : ((s1.addresses_len = 0#usize) && true) = true := by simp [unaddressed]
  unfold idleWake
  rw [ite_eq_left cond]
  exact Nat.lt_of_le_of_lt (lower_le_left _ _) (belowNever_lt _)

/-- With an IPv4 address the link looks again at the next request's time. -/
theorem idleWake_addressed (s1 : Link M A N O N6 R6 Ow) (next : U64) (live : Bool)
    (addressed : s1.addresses_len ≠ 0#usize) : idleWake s1 next live = next := by
  have cond : ¬ (((s1.addresses_len = 0#usize) && live) = true) := by simp [addressed]
  unfold idleWake
  rw [ite_eq_right cond]

/-- What `request_header` does once the spent resolutions of `s1` failed:
the header of a minimal frame when a request goes at `now`, else nothing,
with `arp_due` set to when to look again. -/
inductive RequestHeaderScan (s1 : Link M A N O N6 R6 Ow) (now : U64) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 Ow → Prop
  /-- A request goes: the header of a minimal frame. -/
  | ready {index count : Usize}
      (wanted : Link.wanted mem s1 now = ok index)
      (len : Link.neighbours_len mem s1 = ok count)
      (found : index ≠ count) :
      RequestHeaderScan s1 now (some { len := MIN_FRAME, requested := (), least := 0#usize }) s1
  /-- No request goes: nothing, and `arp_due` set to when to look again. -/
  | idle {index count count' : Usize} {next : U64} {live : Bool} {place : Usize}
      (wanted : Link.wanted mem s1 now = ok index)
      (len : Link.neighbours_len mem s1 = ok count)
      (missing : index = count)
      (nextArp : Link.next_arp mem s1 = ok next)
      (unheld : Link.unheld_live mem s1 now = ok live)
      (free : Link.free_place mem s1 now = ok place)
      (len' : Link.neighbours_len mem s1 = ok count') :
      RequestHeaderScan s1 now none
        { s1 with arp_due := idleDue (idleWake s1 next live) now place count' }

/-- The scan changes nothing but `arp_due`. -/
theorem RequestHeaderScan.frame {s1 s' : Link M A N O N6 R6 Ow} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (scan : RequestHeaderScan mem s1 now o s') : s' = { s1 with arp_due := s'.arp_due } := by
  cases scan <;> rfl

/-- A scan that answers a header found a request to go, and changed
nothing. -/
theorem RequestHeaderScan.ready_of_some {s1 s' : Link M A N O N6 R6 Ow} {now : U64}
    {h : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (scan : RequestHeaderScan mem s1 now (some h) s') :
    s' = s1 ∧ h = { len := MIN_FRAME, requested := (), least := 0#usize } ∧
      ∃ index count, Link.wanted mem s1 now = ok index ∧ Link.neighbours_len mem s1 = ok count ∧
        index ≠ count := by
  cases scan with
  | ready wanted len found => exact ⟨rfl, rfl, _, _, wanted, len, found⟩

/-- The effect relation of `Link::request_header`. -/
inductive RequestHeaderRun (s : Link M A N O N6 R6 Ow) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 Ow → Prop
  /-- Before `arp_due`: nothing. -/
  | early (before : s.now < s.arp_due) : RequestHeaderRun s none s
  /-- From `arp_due`: the spent resolutions fail, then the scan. -/
  | scanned {s1 s' : Link M A N O N6 R6 Ow}
      {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      (due : ¬ s.now < s.arp_due)
      (fail : Link.fail_due_arp mem s s.now = ok s1)
      (scan : RequestHeaderScan mem s1 s.now o s') :
      RequestHeaderRun s o s'

private theorem wake_eq (s1 : Link M A N O N6 R6 Ow) (next : U64) (live : Bool) :
    (if (s1.addresses_len = 0#usize) && live then
      do
      let unheld ← when_ready_at s1.unheld_since s1.keep_ms
      let unheld1 ←
        if unheld = core.num.U64.MAX
        then core.num.U64.MAX - 1#u64
        else ok unheld
      if unheld1 < next
      then ok unheld1
      else ok next
    else ok next) = ok (idleWake s1 next live) := by
  unfold idleWake
  split
  · rw [when_ready_at_eq, Std.bind_ok]
    unfold belowNever lower
    by_cases never : whenReadyAt s1.unheld_since s1.keep_ms = core.num.U64.MAX
    · rw [ite_eq_left never, ite_eq_left never, max_sub_one, Std.bind_ok]
      split <;> rfl
    · rw [ite_eq_right never, ite_eq_right never, Std.bind_ok]
      split <;> rfl
  · rfl

private theorem due_ite (s1 : Link M A N O N6 R6 Ow) (wake now : U64) (place count : Usize) :
    (if ((wake = core.num.U64.MAX) && (now >= beforeNever)) && (place = count)
      then ok ((none : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)),
        { s1 with arp_due := beforeNever })
      else ok (none, { s1 with arp_due := wake })) =
      ok (none, { s1 with arp_due := idleDue wake now place count }) := by
  unfold idleDue
  split <;> rfl

theorem request_header_effect (s : Link M A N O N6 R6 Ow)
    (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 Ow) :
    Link.request_header mem s = ok (o, s') ↔ RequestHeaderRun mem s o s' := by
  constructor
  · intro h
    unfold Link.request_header at h
    by_cases early : s.now < s.arp_due
    · rw [ite_eq_left early] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .early early
    rw [ite_eq_right early] at h
    obtain ⟨s1, fail, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨index, wanted, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨count, len, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    by_cases missing : index = count
    · rw [ite_eq_left missing] at h
      obtain ⟨next, nextArp, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨live, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      rw [wake_eq, Std.bind_ok, max_sub_one, Std.bind_ok] at h
      obtain ⟨place, free, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨count', len', h⟩ := ReceiveBufferProofs.bind_ok_inv h
      rw [due_ite] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .scanned early fail (.idle wanted len missing nextArp unheld free len')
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
      | idle wanted len missing nextArp unheld free len' =>
        rw [len] at len'
        cases Result.ok_injective len'
        rw [wanted, Std.bind_ok, len, Std.bind_ok, ite_eq_left missing,
          nextArp, Std.bind_ok, unheld, Std.bind_ok, wake_eq, Std.bind_ok, max_sub_one, Std.bind_ok,
          free, Std.bind_ok, Std.bind_ok, due_ite]

end LinkEffect
