import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.NoHangs.Mss.SizeLowered
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Effect.Icmp.LimitSegmentFrame

/-! # A size refusal that lowers the send MSS lowers `nhSilentMss`

`lowered_silentMss_lt`: when `limit_segment` lowers the chosen row's send
MSS (`SizeLowered`), the row is connected (`PreparedRowReady.live`) and keeps
its state (`limit_segment_frame`), so its `rowMssLeft` falls. Its
`rowSilent` does not rise: `limit_segment` writes only `owes`, the send MSS,
the path MSS and the congestion state, and of these `rowSilent` reads only
`owes`, in its first term, which is already 1 because a row `prepare` chose
owes (`prepare_row_deferred_facts`). The other rows, the owed ring, the
deferral marks and the time the moves run at are kept. Native run:
`no_hangs.rs` (`size_refusals_one_octet_at_a_time`, `size_lowered`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow effNow_val stepped_eq)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- A row `limit_segment` wrote, from a row that owes: its `rowSilent` is no higher. -/
theorem rowSilent_limited_le {B E : Type} (e : Nat) (m : Bool) {old new : conn.Conn B E}
    {owes : Bool} {sendMss pathMss : U64} {cong : congestion.Congestion}
    (frame : new = { old with
        owes := owes
        incarnation.agreed.send_mss := sendMss
        incarnation.send_cold.path_mss := pathMss
        incarnation.congestion := cong })
    (owed : old.owes = true) :
    rowSilent e m new ≤ rowSilent e m old := by
  have rest : 8 * tickingAt e (coldAt m new) new + 8 * probeAnsBit new + 4 * resetBit new +
      flightPart e (coldAt m new) new =
      8 * tickingAt e (coldAt m old) old + 8 * probeAnsBit old + 4 * resetBit old +
      flightPart e (coldAt m old) old := by
    subst frame; rfl
  have first : (if new.owes = true ∨ coldAt m new = false then 1 else 0) ≤
      (if old.owes = true ∨ coldAt m old = false then 1 else 0) := by
    have one : (if old.owes = true ∨ coldAt m old = false then 1 else 0) = 1 := by simp [owed]
    rw [one]
    split <;> omega
  unfold rowSilent
  omega

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A size refusal that lowers the chosen row's send MSS lowers `mssLeft` and keeps
`nhSilent` from rising. -/
theorem lowered_silentMss_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {limit : U32} {at_ : Usize}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (selected : s₁.prepared = .Row at_)
    (lowered : SizeLowered mem s₁ now limit at_ s') :
    nhSilentMss mem now s' < nhSilentMss mem now s₁ := by
  classical
  obtain ⟨old, row, back, mutRead, limited, lower, hs'⟩ := lowered
  obtain ⟨c, ⟨n, hcnt, hlt, hrow⟩, ready, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel.toRel hprep selected
      nextRel.toRel
  obtain ⟨found, back0, rowRead, mutRead0⟩ := laws.rows.1 s₁.rows at_
  rw [mutRead] at mutRead0
  obtain ⟨hf, hb⟩ := Library.ok_pair_inj mutRead0
  subst hf
  subst hb
  obtain rfl : old = c := Option.some.inj (ok_inj (rowRead.symm.trans hrow))
  obtain ⟨_, c', ⟨_, _, _, hc'⟩, _, _, _, owed⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep selected
  obtain rfl : c' = old := Option.some.inj (ok_inj (hc'.symm.trans rowRead))
  obtain ⟨_, _, _, _, frame⟩ := TcpEffect.limit_segment_frame limited
  obtain ⟨newCount, newRead⟩ := laws.rows.2.1 s₁.rows at_ c' back mutRead row
  -- The host after the move.
  have hrows : s'.rows = back (some row) := by rw [hs', stepped_eq]
  have hclk : s'.clock = effNow s₁ now := by rw [hs', stepped_eq]; rfl
  have howed : s'.owed_len = s₁.owed_len := by rw [hs', stepped_eq]
  have hmask : s'.deferred_mask = s₁.deferred_mask := by rw [hs', stepped_eq]
  have hat : s'.deferred_at = s₁.deferred_at := by rw [hs', stepped_eq]
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n := by
    rw [hrows]; exact newCount.trans hcnt
  have hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some row) := by rw [hrows, newRead at_]; simp
  have hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := by
    intro j hj; rw [hrows, newRead j]; simp [hj]
  have he : effAt now s' = effAt now s₁ := by
    rw [effAt_eq, effAt_eq, effNow_val, effNow_val, hclk, effNow_val]
    omega
  have hm : marksAt (effAt now s₁) s' = marksAt (effAt now s₁) s₁ := by
    unfold marksAt; rw [hat]
  have hd' : owedDeferredAt (effAt now s₁) s' ↔ owedDeferredAt (effAt now s₁) s₁ := by
    unfold owedDeferredAt; rw [hat, hmask]
  -- The row.
  have silentLe := rowSilent_limited_le (effAt now s₁) (marksAt (effAt now s₁) s₁) frame owed
  have mssLt : rowMssLeft row < rowMssLeft c' := by
    rw [rowMssLeft_eq_budget, rowMssLeft_eq_budget]
    exact rowMssBudget_live_lt ready.live (by rw [frame]) lower
  have upd := sumRows_update mem s₁.rows s'.rows
    (rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁)) n at_ c' row hcnt hcnt' hlt rowRead
    hrow' hother
  have updM := sumRows_update mem s₁.rows s'.rows rowMssLeft n at_ c' row hcnt hcnt' hlt rowRead
    hrow' hother
  unfold nhSilentMss nhSilent mssLeft
  rw [he, hm, howed]
  simp only [hd']
  omega

end TcpLayerNoHangs
