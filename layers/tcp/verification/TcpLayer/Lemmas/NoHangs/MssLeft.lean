import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel

/-! # The send MSS the rows can still lose

A size refusal that lowers a row's send MSS (`Tcp::too_large_chosen`,
lib.rs) drops the prepared segment, and the row owes it again: `nhSilent` is
kept (`no_hangs.rs`, `no_hangs_below_too_large`). `mssLeft` counts the send
MSS of the connected rows, which such a refusal lowers and no other silent
move raises; `nhSilentMss = nhSilent + mssLeft` falls on every silent move.

`nhSilentMss_le_ticks`: per row, `rowSilent` is within `rowTicks` and the
send MSS within `sendMssBudget` (`device_mss_sync`, `deviceMss_le_of_range`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The send MSS a row can still lose: its send MSS while it is connected. -/
noncomputable def rowMssLeft {Bf Rn : Type} (r : conn.Conn Bf Rn) : Nat := by
  classical
  exact if HasFourTuple r.incarnation.state then r.incarnation.agreed.send_mss.val else 0

/-- The send MSS the host's rows can still lose. -/
noncomputable def mssLeft (s : Tcp M Bf Rn Rw Ow) : Nat :=
  sumRows mem s.rows rowMssLeft

/-- **What silent moves at `now` can still do**, size refusals counted. -/
noncomputable def nhSilentMss (now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  nhSilent mem now s + mssLeft mem s

private theorem range_map_sum_add (n : Nat) (f g : Nat → Nat) :
    ((List.range n).map f).sum + ((List.range n).map g).sum =
      ((List.range n).map fun k => f k + g k).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    omega

theorem sumRows_add (t : Rw) (f g : conn.Conn Bf Rn → Nat) :
    sumRows mem t f + sumRows mem t g = sumRows mem t (fun r => f r + g r) := by
  classical
  unfold sumRows
  rw [range_map_sum_add]
  congr 1
  apply List.map_congr_left
  intro k _
  unfold rowVal
  split <;> rfl

/-- `rowMssLeft` is the burst measure's `rowMssBudget`: both count the send MSS of a
row whose state has its four-tuple. -/
theorem rowMssLeft_eq_budget {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    rowMssLeft r = rowMssBudget r := by
  classical
  unfold rowMssLeft rowMssBudget
  cases hs : r.incarnation.state <;> simp [HasFourTuple]

theorem mssLeft_eq (s : Tcp M Bf Rn Rw Ow) : mssLeft mem s = mssBudget mem s := by
  unfold mssLeft mssBudget
  rw [show (rowMssLeft : conn.Conn Bf Rn → Nat) = rowMssBudget from funext rowMssLeft_eq_budget]

/-- A move that keeps a row's send MSS and moves its state as `output.Conn.sent` may
(`SentCorePreserved.state_step`) keeps its `rowMssBudget`, or lowers it. -/
theorem rowMssBudget_le_of_step {B E : Type} {before after : conn.Conn B E}
    (mss : after.incarnation.agreed.send_mss = before.incarnation.agreed.send_mss)
    (step : after.incarnation.state = before.incarnation.state ∨
      (before.incarnation.state = .SynReceived ∧ after.incarnation.state = .FinWait1) ∨
      (before.incarnation.state = .Established ∧ after.incarnation.state = .FinWait1) ∨
      (before.incarnation.state = .CloseWait ∧ after.incarnation.state = .LastAck)) :
    rowMssBudget after ≤ rowMssBudget before := by
  rcases step with same | ⟨b, a⟩ | ⟨b, a⟩ | ⟨b, a⟩
  · exact (rowMssBudget_eq same mss).le
  all_goals simp only [rowMssBudget, b, a, mss, Nat.le_refl]

variable {mem}

/-- A row the host holds can lose at most `sendMssBudget` of send MSS. -/
theorem rowMssLeft_le {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {r : conn.Conn Bf Rn} (slot : SlotSome mem s i r) :
    rowMssLeft r ≤ sendMssBudget := by
  classical
  unfold rowMssLeft sendMssBudget
  split
  · rename_i four
    obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
    obtain ⟨_, _, matched, _⟩ := ((hRows.slot_wf i r slot).connected four).matched
    have fits : r.incarnation.agreed.send_mss.val +
        (match r.incarnation.agreed.stamps with | .On => 12 | .Off => 0) ≤
        (TcpEffect.deviceMss r.incarnation.ends.network deviceMtu).val :=
      matched.device_mss_sync four
    have dm := TcpLayerTopTimersQuiet.deviceMss_le_of_range r.incarnation.ends.network
      rel.toRel.clock_inv.device_mtu_range
    cases hs : r.incarnation.agreed.stamps <;> simp only [hs] at fits <;> omega
  · omega

/-- **`nhSilentMss` is within `tcpTicks`**, on a related state with the arena
counts and the rows' capacities of `s₁`. -/
theorem nhSilentMss_le_ticks {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s₁ s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (fixed : Fixed mem s₁ s) :
    nhSilentMss mem now s ≤ tcpTicks mem s₁ := by
  classical
  have hrows := sumRows_le_slots mem s
    (fun r => rowSilent (effAt now s) (marksAt (effAt now s) s) r + rowMssLeft r)
    (capTicks mem) (fun i r slot => by
      obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
      obtain ⟨_, hlen, _, _⟩ := (hRows.slot_wf i r slot).send_ring
      have hle := rowSilent_le (effAt now s) (marksAt (effAt now s) s) r
      have b := rowMssLeft_le rel slot
      show _ + _ ≤ _
      unfold capTicks rowTicks
      rw [bufLen_eq_view laws]
      unfold rowFlight at hle
      omega)
  have add := sumRows_add mem s.rows
    (rowSilent (effAt now s) (marksAt (effAt now s) s)) rowMssLeft
  have hticks : sumRows mem s.rows (capTicks mem) = rowsTicks mem s₁ :=
    rowsTicks_of_fixed mem fixed
  have howed : s.owed_len.val ≤ owedPlaces mem s := by
    have le := rel.clock_inv.owed_len_le
    rw [owedPlaces_of_eq mem ((owedLaw laws).as_ref s.owed)]
    exact le
  rw [fixed.owed] at howed
  have hhead : (if 0 < s.owed_len.val ∧ ¬ owedDeferredAt (effAt now s) s then 1 else 0) ≤ 1 := by
    split <;> omega
  unfold nhSilentMss mssLeft nhSilent tcpTicks
  omega

end TcpLayerNoHangs
