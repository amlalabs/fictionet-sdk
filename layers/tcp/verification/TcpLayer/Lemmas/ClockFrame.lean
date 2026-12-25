import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Cookie.SentAt

/-! # The frame of `ClockInv`

`ClockInv` reads the host's key, call log, clock, owed ring, turn, row table
deferred mark, cookie codec, the stashed cookie MTU and the device MTU, and that the
resets it queues for segments are dated (`resets`, which `clock_same` closes for concrete events that
queue none). `ClockPart` names those parts and `ClockPart.Same` says a step keeps one; `ClockFld.reads` lists the parts each field of `ClockInv`
reads. `ClockInv.frame` then gives the invariant after a step from the one
before it, the parts the step keeps, and a proof of only the fields that read
a part the step changes (`ClockFld.Touched`).

Use: `refine hc.frame [changed parts] ?_ ?_`, then `clock_same`, which leaves
one goal per kept part (`case owed => ...`), and `clock_rest`, which leaves one
goal per touched field (`case clock_eq => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The host parts `ClockInv` reads. `clockLe` is the clock not going back,
read by the fields that only bound something by the clock. -/
inductive ClockPart where
  | key | log | resets | clock | clockLe | owed | owedLen | owedStart | turn | count | rows
  | deferredMask | deferredAt | cookies | cookieSentAt | cookieAckMtu | deviceMtu
  deriving DecidableEq

/-- The fields of `ClockInv`. -/
inductive ClockFld where
  | key_eq | non_decreasing | arrivals_dated | clock_eq | host_time_le
  | owed_cap_pos | owed_cap_ok | owed_room | owed_len_le | owed_start_lt
  | turn_bound | deferred_clock | row_now_le | row_ecn_hold_clock | row_fresh_isn
  | clock_lt_far | cookie_key_sync | cookie_ack_mtu_zero | device_mtu_eq | device_mtu_range
  deriving DecidableEq

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Host `s'` with log `l'` keeps part `p` of host `s` with log `l`. -/
def ClockPart.Same (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) : ClockPart → Prop
  | .key => s'.key = s.key
  | .log => l' = l
  | .resets => ArrivalsDated l → ArrivalsDated l'
  | .clock => s'.clock = s.clock
  | .clockLe => s.clock.val ≤ s'.clock.val
  | .owed => s'.owed = s.owed
  | .owedLen => s'.owed_len = s.owed_len
  | .owedStart => s'.owed_start = s.owed_start
  | .turn => s'.turn = s.turn
  | .count => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  | .rows => s'.rows = s.rows
  | .deferredMask => s'.deferred_mask = s.deferred_mask
  | .deferredAt => s'.deferred_at = s.deferred_at
  | .cookies => s'.cookies = s.cookies
  | .cookieSentAt => s'.cookieSentAt = s.cookieSentAt
  | .cookieAckMtu => s'.cookie_ack_mtu = s.cookie_ack_mtu
  | .deviceMtu => s'.device_mtu = s.device_mtu

/-- The parts field `f` reads. -/
def ClockFld.reads : ClockFld → List ClockPart
  | .key_eq => [.key]
  | .non_decreasing => [.log]
  | .arrivals_dated => [.resets]
  | .clock_eq => [.log, .clock]
  | .host_time_le => [.log, .clockLe]
  | .owed_cap_pos | .owed_cap_ok | .owed_room => [.owed]
  | .owed_len_le => [.owed, .owedLen]
  | .owed_start_lt => [.owed, .owedStart]
  | .turn_bound => [.count, .turn]
  | .deferred_clock => [.deferredMask, .deferredAt, .clockLe]
  | .row_now_le | .row_ecn_hold_clock | .row_fresh_isn => [.rows, .clockLe]
  | .clock_lt_far => [.clock]
  | .cookie_key_sync => [.cookies]
  | .cookie_ack_mtu_zero => [.cookieAckMtu]
  | .device_mtu_eq => [.deviceMtu]
  | .device_mtu_range => []

variable (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
  (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)

/-- Field `f` of `ClockInv` for host `s` and log `l`. -/
def ClockFld.holds (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : ClockFld → Prop
  | .key_eq => s.key = key
  | .non_decreasing => NonDecreasing l
  | .arrivals_dated => ArrivalsDated l
  | .clock_eq => s.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l
  | .host_time_le => ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ s.clock.val
  | .owed_cap_pos => 0 < ((owedLaw laws).view s.owed).length
  | .owed_cap_ok => ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  | .owed_room => config.resets.val ≤ ((owedLaw laws).view s.owed).length
  | .owed_len_le => s.owed_len.val ≤ ((owedLaw laws).view s.owed).length
  | .owed_start_lt => s.owed_start.val < ((owedLaw laws).view s.owed).length
  | .turn_bound => ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n →
      0 < n.val → s.turn.val < n.val
  | .deferred_clock => s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val
  | .row_now_le => ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val
  | .row_ecn_hold_clock => ∀ i row, SlotSome mem s i row → EcnHoldClock row s.clock
  | .row_fresh_isn => ∀ i row, SlotSome mem s i row → FreshIsnClock key row s.clock
  | .clock_lt_far => s.clock.val < seq.FAR.val
  | .cookie_key_sync => s.cookies = tcpCodecs cookieKey
  | .cookie_ack_mtu_zero => s.cookie_ack_mtu = 0#u32
  | .device_mtu_eq => s.device_mtu = deviceMtu
  | .device_mtu_range => deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)

end

/-- Field `f` reads a part in `changed`. -/
def ClockFld.Touched (f : ClockFld) (changed : List ClockPart) : Bool :=
  f.reads.any (fun p => decide (p ∈ changed))

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}

theorem ClockInv.field (h : ClockInv mem laws config key cookieKey deviceMtu s l) :
    ∀ f : ClockFld, f.holds mem laws config key cookieKey deviceMtu s l
  | .key_eq => h.key_eq
  | .non_decreasing => h.non_decreasing
  | .arrivals_dated => h.arrivals_dated
  | .clock_eq => h.clock_eq
  | .host_time_le => h.host_time_le
  | .owed_cap_pos => h.owed_cap_pos
  | .owed_cap_ok => h.owed_cap_ok
  | .owed_room => h.owed_room
  | .owed_len_le => h.owed_len_le
  | .owed_start_lt => h.owed_start_lt
  | .turn_bound => h.turn_bound
  | .deferred_clock => h.deferred_clock
  | .row_now_le => h.row_now_le
  | .row_ecn_hold_clock => h.row_ecn_hold_clock
  | .row_fresh_isn => h.row_fresh_isn
  | .clock_lt_far => h.clock_lt_far
  | .cookie_key_sync => h.cookie_key_sync
  | .cookie_ack_mtu_zero => h.cookie_ack_mtu_zero
  | .device_mtu_eq => h.device_mtu_eq
  | .device_mtu_range => h.device_mtu_range

theorem ClockInv.ofFields (h : ∀ f : ClockFld, f.holds mem laws config key cookieKey deviceMtu s l) :
    ClockInv mem laws config key cookieKey deviceMtu s l where
  key_eq := h .key_eq
  non_decreasing := h .non_decreasing
  arrivals_dated := h .arrivals_dated
  clock_eq := h .clock_eq
  host_time_le := h .host_time_le
  owed_cap_pos := h .owed_cap_pos
  owed_cap_ok := h .owed_cap_ok
  owed_room := h .owed_room
  owed_len_le := h .owed_len_le
  owed_start_lt := h .owed_start_lt
  turn_bound := h .turn_bound
  deferred_clock := h .deferred_clock
  row_now_le := h .row_now_le
  row_ecn_hold_clock := h .row_ecn_hold_clock
  row_fresh_isn := h .row_fresh_isn
  clock_lt_far := h .clock_lt_far
  cookie_key_sync := h .cookie_key_sync
  cookie_ack_mtu_zero := h .cookie_ack_mtu_zero
  device_mtu_eq := h .device_mtu_eq
  device_mtu_range := h .device_mtu_range

/-- A field holds after a step that keeps every part it reads. -/
theorem ClockFld.frame (f : ClockFld) (hs : ∀ p ∈ f.reads, p.Same mem s l s' l')
    (h : f.holds mem laws config key cookieKey deviceMtu s l) : f.holds mem laws config key cookieKey deviceMtu s' l' := by
  have slots (same : s'.rows = s.rows) {i : Usize} {row : conn.Conn Bf Rn}
      (hslot : SlotSome mem s' i row) : SlotSome mem s i row := by
    unfold SlotSome at hslot ⊢; rw [same] at hslot; exact hslot
  cases f <;> simp only [ClockFld.reads, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ClockPart.Same] at hs <;> dsimp only [ClockFld.holds] at h ⊢
  case key_eq => rw [hs]; exact h
  case non_decreasing => rw [hs]; exact h
  case arrivals_dated => exact hs h
  case clock_eq => rw [hs.1, hs.2]; exact h
  case host_time_le =>
    rw [hs.1]
    exact fun e he ta hta => Nat.le_trans (h e he ta hta) hs.2
  case owed_cap_pos => rw [hs]; exact h
  case owed_cap_ok => rw [hs]; exact h
  case owed_room => rw [hs]; exact h
  case owed_len_le => rw [hs.1, hs.2]; exact h
  case owed_start_lt => rw [hs.1, hs.2]; exact h
  case turn_bound =>
    intro n hn hpos
    rw [hs.2]
    exact h n (by rw [← hs.1]; exact hn) hpos
  case deferred_clock =>
    obtain ⟨hmask, hat, hle⟩ := hs
    intro hm
    rw [hat]; rw [hmask] at hm
    exact Nat.le_trans (h hm) hle
  case row_now_le => exact fun i row hslot => Nat.le_trans (h i row (slots hs.1 hslot)) hs.2
  case row_ecn_hold_clock => exact fun i row hslot => (h i row (slots hs.1 hslot)).clock_mono hs.2
  case row_fresh_isn => exact fun i row hslot => (h i row (slots hs.1 hslot)).clock_mono hs.2
  case clock_lt_far => rw [hs]; exact h
  case cookie_key_sync => rw [hs]; exact h
  case cookie_ack_mtu_zero => rw [hs]; exact h
  case device_mtu_eq => rw [hs]; exact h
  case device_mtu_range => exact h

/-- The frame theorem: a step that changes only the parts in `changed` keeps
every field of `ClockInv` that reads none of them; the step proves the
touched fields. -/
theorem ClockInv.frame (h : ClockInv mem laws config key cookieKey deviceMtu s l) (changed : List ClockPart)
    (hsame : ∀ p, p ∉ changed → p.Same mem s l s' l')
    (hrest : ∀ f : ClockFld, f.Touched changed = true → f.holds mem laws config key cookieKey deviceMtu s' l') :
    ClockInv mem laws config key cookieKey deviceMtu s' l' := by
  refine ClockInv.ofFields fun f => ?_
  cases ht : f.Touched changed with
  | true => exact hrest f ht
  | false =>
    refine f.frame (fun p hp => hsame p fun hc => ?_) (h.field f)
    simp only [ClockFld.Touched, List.any_eq_false, decide_eq_true_eq] at ht
    exact ht p hp hc

/-- A call at `now` runs at a clock below `FAR`: `callTime now` is, and so is the host clock. -/
theorem ClockInv.call_lt_far (h : ClockInv mem laws config key cookieKey deviceMtu s l) (now : U64) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now < seq.FAR.val := by
  show max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) < seq.FAR.val
  rw [← h.clock_eq]
  exact Nat.max_lt.mpr ⟨TcpLayerStepClock.callTime_lt_far now, h.clock_lt_far⟩

theorem ClockInv.max_call_lt_far (h : ClockInv mem laws config key cookieKey deviceMtu s l) (now : U64) :
    max s.clock.val (callTime now) < seq.FAR.val :=
  Nat.max_lt.mpr ⟨h.clock_lt_far, TcpLayerStepClock.callTime_lt_far now⟩

theorem ClockInv.call_max_lt_far (h : ClockInv mem laws config key cookieKey deviceMtu s l) (now : U64) :
    max (callTime now) s.clock.val < seq.FAR.val :=
  Nat.max_lt.mpr ⟨TcpLayerStepClock.callTime_lt_far now, h.clock_lt_far⟩

end

/-- After `refine hc.frame changed ?_ ?_`, on the first goal: the kept parts
that hold by `rfl` or by a hypothesis are closed; one goal is left per other
kept part, named by the part, stated as `ClockPart.Same` unfolded. -/
macro "clock_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [ClockPart.Same]; try first | with_reducible (first | rfl | assumption) | arrivals_kept)))

/-- After `refine hc.frame changed ?_ ?_`, on the second goal: one goal per
touched field, named by the field, stated as `ClockFld.holds` unfolded. -/
macro "clock_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;>
    first | exact absurd hf (by decide) | (clear hf; dsimp only [ClockFld.holds])))

end TcpLayerTopInv
