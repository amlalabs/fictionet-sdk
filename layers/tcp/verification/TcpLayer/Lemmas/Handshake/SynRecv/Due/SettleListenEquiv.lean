import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends find_for_congr_ok)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

open TcpLayerArrive (ok_inj)

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = ok b) : ∃ a, x = ok a ∧ f a = ok b :=
  TcpLayerScoreboard.bind_ok_inv h

theorem matched_conn_ends_eq {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r1 net sp dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r2 net sp dp) :
    r1.ends = r2.ends := by
  have toEnds : ∀ r : conn.Conn B E,
      TcpLayerTopHandshakeSpecs.MatchesPeerConn r net sp dp →
      ends_of net sp dp = ok r.ends := by
    intro r hm
    obtain ⟨_, hlp, hrp, hnet⟩ := hm
    apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ hrp.symm hlp.symm
    cases rn : r.ends.network <;> cases net <;> simp only [rn, NetMatches] at hnet ⊢
    all_goals exact ⟨hnet.2.symm, hnet.1.symm⟩
  exact Result.ok_injective ((toEnds r1 h1).symm.trans (toEnds r2 h2))

theorem bounds_overlap_of_both_match_listen {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerListen r1 net dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerListen r2 net dp) :
    bounds_overlap r1.bound r2.bound = ok true := by
  have hm1 := h1.2.2
  have hm2 := h2.2.2
  cases hb1 : r1.bound with
  | Any => simp [bounds_overlap]
  | V4 a1 =>
    cases hb2 : r2.bound with
    | Any => simp [bounds_overlap]
    | V4 a2 =>
      cases net with
      | V4 _ dst =>
        simp only [hb1, hb2] at hm1 hm2
        subst hm1; subst hm2
        simp [bounds_overlap]
      | V6 _ _ =>
        simp [hb1] at hm1
    | V6 a2 =>
      cases net with
      | V4 _ _ => simp [hb2] at hm2
      | V6 _ _ => simp [hb1] at hm1
  | V6 a1 =>
    cases hb2 : r2.bound with
    | Any => simp [bounds_overlap]
    | V4 a2 =>
      cases net with
      | V4 _ _ => simp [hb1] at hm1
      | V6 _ _ => simp [hb2] at hm2
    | V6 a2 =>
      cases net with
      | V4 _ _ => simp [hb1] at hm1
      | V6 _ dst =>
        simp only [hb1, hb2] at hm1 hm2
        subst hm1; subst hm2
        simp [bounds_overlap]

/-- After an RTO backoff or calm tick that keeps a `SYN-RECEIVED` row in
`SYN-RECEIVED` at clock `eff`, no timer on the ticked row is due at `eff`. -/
theorem synRecv_stay_not_due_of_timers {B E : Type} {current : conn.Conn B E} {eff : U64}
    (hwake : current.timers.wake.val = min current.timers.retransmit.val
      (min current.timers.ack.val (min current.timers.time_wait.val
        (min current.timers.persist.val current.timers.idle.val))))
    (hrt : current.timers.retransmit = seq.FAR ∨ eff.val < current.timers.retransmit.val)
    (hak : current.timers.ack = seq.FAR ∨ eff.val < current.timers.ack.val)
    (htw : current.timers.time_wait = seq.FAR)
    (hpe : current.timers.persist = seq.FAR ∨ eff.val < current.timers.persist.val)
    (hid : current.timers.idle = seq.FAR ∨ eff.val < current.timers.idle.val) :
    ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR) := by
  rintro ⟨hle, hlt⟩
  have hlt' : current.timers.wake.val < seq.FAR.val := hlt
  have allGtOrFar : ∀ x : U64, (x = seq.FAR ∨ eff.val < x.val) → eff.val < x.val ∨ x.val = seq.FAR.val := by
    intro x hx
    rcases hx with rfl | hg
    · exact Or.inr rfl
    · exact Or.inl hg
  have c1 := allGtOrFar _ hrt
  have c2 := allGtOrFar _ hak
  have c3 : current.timers.time_wait.val = seq.FAR.val := congrArg UScalar.val htw
  have c4 := allGtOrFar _ hpe
  have c5 := allGtOrFar _ hid
  rw [hwake] at hle hlt'
  omega

variable {M Bf Rn Rw Ow : Type}

theorem tcpRowsEquiv_symm {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} (h : TcpRowsEquiv mem a b) : TcpRowsEquiv mem b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, fun j => (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).symm, h.generation.symm⟩

theorem tcpRowsEquiv_with_rows {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} {rA rB : Rw} (h : TcpRowsEquiv mem a b)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rA =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rB)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rA j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rB j) :
    TcpRowsEquiv mem { a with rows := rA } { b with rows := rB } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, hrow, h.generation⟩

theorem row_would_owe_reset_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_]

theorem listen_syn_would_owe_reset_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) :
    Tcp.listen_syn_would_owe_reset mem a at_ sg mss =
      Tcp.listen_syn_would_owe_reset mem b at_ sg mss := by
  unfold Tcp.listen_syn_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_]

private theorem has_listen_conflict_loop_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    (at_ : Usize) (port : U16) (bound : conn.Bound) (count : Usize) :
    Tcp.has_listen_conflict_loop mem a.rows at_ port bound count 0#usize =
      Tcp.has_listen_conflict_loop mem b.rows at_ port bound count 0#usize := by
  have ha : ∀ j : Usize, ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 a.rows j; exact ⟨o, hr⟩
  have hb : ∀ j : Usize, ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 b.rows j; exact ⟨o, hr⟩
  obtain ⟨va, hva, hiffa⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem a.rows at_ port bound count ha count.val 0#usize (by omega)
  obtain ⟨vb, hvb, hiffb⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem b.rows at_ port bound count hb count.val 0#usize (by omega)
  rw [hva, hvb]
  congr 1
  have hiff : va = true ↔ vb = true := by
    rw [hiffa, hiffb]
    unfold TcpLayerTopHandshakeSynRecvSettle.ConflictFrom
    simp only [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  cases va <;> cases vb <;> simp_all

theorem settle_listen_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {closed : Bool}
    (hobs : TcpRowsEquiv mem a b)
    (hset : Tcp.settle_listen mem b at_ = ok (closed, b')) :
    ∃ a', Tcp.settle_listen mem a at_ = ok (closed, a') ∧ TcpRowsEquiv mem a' b' := by
  unfold Tcp.settle_listen at hset ⊢
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_]
  obtain ⟨o, ho, hset⟩ := bind_ok_inv hset
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hset)
    exact ⟨a, rfl, hobs⟩
  | some row =>
    dsimp only at hset ⊢
    obtain ⟨cfl, hcfl, hbr⟩ := bind_ok_inv hset
    have hcflA : Tcp.has_listen_conflict mem a at_ row.incarnation.ends.local_port row.bound = ok cfl := by
      unfold Tcp.has_listen_conflict at hcfl ⊢
      obtain ⟨cnt, hcnt, hloop⟩ := bind_ok_inv hcfl
      rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, bind_ok]
      rw [has_listen_conflict_loop_equiv laws hobs at_ row.incarnation.ends.local_port row.bound cnt]
      exact hloop
    rw [hcflA, bind_ok]
    cases cfl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
      exact ⟨a, rfl, hobs⟩
    | true =>
      simp only [↓reduceIte] at hbr ⊢
      obtain ⟨⟨ob, backb⟩, hmutb, hbr⟩ := bind_ok_inv hbr
      simp only [uncurry_apply_pair] at hbr
      obtain ⟨oa, backa, hrda, hmuta⟩ := laws.rows.1 a.rows at_
      have hoa_eq : oa = ob := by
        obtain ⟨ob', _, hrdb, hmutb'⟩ := laws.rows.1 b.rows at_
        rw [hmutb] at hmutb'
        have h1 : ob' = ob := (Prod.mk.inj (ok_inj hmutb')).1.symm
        have h2 := hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_
        rw [hrda, hrdb, h1] at h2
        exact ok_inj h2
      subst hoa_eq
      rw [hmuta, bind_ok]; simp only [uncurry_apply_pair]
      cases oa with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        have hba : backa none = a.rows := laws.rows.2.2.2 a.rows at_ backa hmuta
        have hbb : backb none = b.rows := laws.rows.2.2.2 b.rows at_ backb hmutb
        refine ⟨{ a with rows := backa none }, rfl, ?_⟩
        rw [hba, hbb]; exact hobs
      | some row1 =>
        dsimp only at hbr ⊢
        obtain ⟨row2, hcl, hbr⟩ := bind_ok_inv hbr
        rw [hcl, bind_ok]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        obtain ⟨hca, hra⟩ := laws.rows.2.1 a.rows at_ row1 backa hmuta row2
        obtain ⟨hcb, hrb⟩ := laws.rows.2.1 b.rows at_ row1 backb hmutb row2
        refine ⟨{ a with rows := backa (some row2) }, rfl, tcpRowsEquiv_with_rows hobs
          (hca.trans (hobs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcb.symm)) fun j => ?_⟩
        rw [hra j, hrb j]
        split
        · rfl
        · exact hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

theorem owe_with_ts_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} {a b b' : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (howe : Tcp.owe_with_ts mem b ends reply tos hop ts_p ts_v ts_e = ok b') :
    ∃ a', Tcp.owe_with_ts mem a ends reply tos hop ts_p ts_v ts_e = ok a' ∧
      TcpRowsEquiv mem a' b' := by
  obtain ⟨hoved, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩ := hobs
  unfold Tcp.owe_with_ts at howe ⊢
  obtain ⟨⟨places, back⟩, hasm, howe⟩ := bind_ok_inv howe
  rw [hoved, hasm, bind_ok]; simp only [uncurry_apply_pair] at howe ⊢
  have hfull_iff : a.owed_len >= Slice.len places ↔ b.owed_len >= Slice.len places := by rw [hlen]
  by_cases hfull : b.owed_len >= Slice.len places
  · have hfullA : a.owed_len >= Slice.len places := hfull_iff.mpr hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    obtain rfl := ok_inj howe
    exact ⟨{ a with owed := back places }, rfl,
      ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩⟩
  · have hfullA : ¬ (a.owed_len >= Slice.len places) := mt hfull_iff.mp hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    cases reply with
    | None =>
      dsimp only at howe ⊢
      obtain rfl := ok_inj howe
      exact ⟨{ a with owed := back places }, rfl,
        ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩⟩
    | Reset seq =>
      dsimp only at howe ⊢
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩⟩
    | ResetAck ack =>
      dsimp only at howe ⊢
      obtain ⟨fl, hfl, howe⟩ := bind_ok_inv howe
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hfl, bind_ok, hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩⟩

/-- Quiet-row `tick_row_for_take` lemma for `after0` when `current` is quiet
at `eff` (`¬ (wake ≤ eff ∧ wake < FAR)` and `¬ (eff = FAR ∧ tw_at_far = true)`). -/
theorem tick_row_for_take_quiet_of_open
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {after after0 : Tcp M Bf Rn Rw Ow} {slot : Usize} {current : conn.Conn Bf Rn} {eff : U64}
    (hobs : TcpRowsEquiv mem after0 after)
    (hslot : SlotSome mem after slot current)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hneClosed : current.state ≠ .Closed)
    (hrep : current.reports.pending = true → after.reports_owed = true)
    (hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true) :
    ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after := by
  obtain ⟨ho, hos, hol, hk, ht, hp, hb, hre, hae, hdm, hda, hclk, hcnt0, hrow0, hgen0⟩ := hobs
  obtain ⟨_, _, _, hread⟩ := hslot
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 after0.rows slot
  have hread0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after0.rows slot = ok (some current) :=
    (hrow0 slot).trans hread
  rw [hread0] at hrd
  obtain rfl := ok_inj hrd
  have hrun : TcpLayerTopTimersTickTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      current eff current := by
    unfold TcpLayerTopTimersTickTake.TickRun
    have hnot : ¬ ((current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :=
      fun h0 => h0.elim hnotWake hnotFar
    simp only [hnot, ↓reduceIte]
    have hlt : ¬ eff > current.now := by rw [hnow]; exact Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte]
  have hback : TcpLayerTopTimersTickTake.backToListen current.state current.state = false := by
    unfold TcpLayerTopTimersTickTake.backToListen
    cases current.state <;> rfl
  have hcl : TcpLayerTopTimersTickTake.stateClosed current.state = false := by
    cases hst : current.state <;> simp only [TcpLayerTopTimersTickTake.stateClosed]
    exact absurd hst hneClosed
  have htk := TcpLayerTopTimersTickTake.tick_row_for_take_spec mem after0 slot eff current current back hmut hrun
  simp only [hback, Bool.false_eq_true, ↓reduceIte, hcl] at htk
  refine ⟨TcpLayerTopTimersTickTake.raiseFlags current { after0 with rows := back (some current) },
    htk, ?_⟩
  obtain ⟨hcnt, hrow⟩ := laws.rows.2.1 after0.rows slot current back hmut current
  have hrep0 : (current.reports.pending || after0.reports_owed) = after.reports_owed := by
    rw [hre]
    cases hp : current.reports.pending
    · rfl
    · rw [hrep hp]; rfl
  have hadv0 : (current.retrans.negative_advice_owed || after0.advice_owed) = after.advice_owed := by
    rw [hae]
    cases ha : current.retrans.negative_advice_owed
    · rfl
    · rw [hadv ha]; rfl
  refine ⟨ho, hos, hol, hk, ht, hp, hb, hrep0, hadv0, hdm, hda, hclk, hcnt.trans hcnt0, fun j => ?_, hgen0⟩
  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some current)) j = _
  rw [hrow j]
  split
  · rename_i heq; subst heq; exact hread.symm
  · exact hrow0 j

/-! ## Section 4: Six-branch Phase 4 due-tick dispatch for sent `SYN-RECEIVED` rows -/

/-- Outcome of `tick_row_for_take` on a due sent `SYN-RECEIVED` row at `eff`. -/
inductive SynRecvDueTickOutcome {Bf Rn : Type} (row : conn.Conn Bf Rn) (eff : U64) :
    Bool → conn.Conn Bf Rn → Prop where
  | closed (current : conn.Conn Bf Rn) (hst : current.state = .Closed) :
      SynRecvDueTickOutcome row eff true current
  | listen (current : conn.Conn Bf Rn)
      (hst : current.state = .Listen)
      (hnow : current.now = eff)
      (hwake : current.timers.wake = seq.FAR)
      (hport : current.ends.local_port = row.ends.local_port)
      (hbound : current.bound = row.bound)
      (hpassive : row.opened = conn.Opened.Passive)
      (hnotTw : row.reopen.from_tw = false) :
      SynRecvDueTickOutcome row eff false current
  | timeWait (current : conn.Conn Bf Rn)
      (hst : current.state = .TimeWait)
      (hnow : current.now = eff)
      (hnotTw : TcpLayerTopCloseSpec.isTimeWaitDue current eff = false)
      (hrtoFar : current.incarnation.timers.retransmit = seq.FAR)
      (hutFar : current.user_timeout_at = seq.FAR)
      (hends : current.ends = row.ends)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynRecvDueTickOutcome row eff false current
  | synRecv (current : conn.Conn Bf Rn)
      (hst : current.state = .SynReceived)
      (hnow : current.now = eff)
      (hsent : current.send.iss.val < current.send.max.val)
      (hends : current.ends = row.ends)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynRecvDueTickOutcome row eff false current

/-- When an open tick leaves slot `slot` in `LISTEN` and the reset ring is full
and the listener would owe a reset (`ACK` or zero-MSS `SYN`), `Tcp.take_general`
answers `(.Untaken, after)`. -/
theorem take_general_open_listen_untaken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s0 after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {wr ow : Bool}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfull : after.owed_len = Slice.len ((owedLaw laws).view after.owed))
    (hwr : Tcp.row_would_owe_reset mem after slot sg = ok wr)
    (how : Tcp.listen_syn_would_owe_reset mem after slot sg decoded.options.mss = ok ow)
    (hor : (wr || ow) = true) :
    Tcp.take_general mem s0 net bytes sy ce eff = ok (.Untaken, after) := by
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  unfold Tcp.take_general
  rw [hs0_clk, bind_ok]; simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]; dsimp only
  rw [hseg, bind_ok, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hmarks with ⟨hs, rfl, rfl⟩ | ⟨e, hs, rfl⟩
  all_goals simp only [hs, bind_ok, uncurry_apply_pair]
  all_goals first
    | rw [TcpLayerTopHandshakeTakeRow.seg_stamps_none sg hs]
    | rw [TcpLayerTopHandshakeTakeRow.seg_stamps_some sg _ hs]
  all_goals
    rw [hfind, bind_ok]; dsimp only
    rw [htick, bind_ok]; simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull, ↓reduceIte, hwr, bind_ok]
    cases wr with
    | true => simp
    | false =>
      simp only [Bool.false_or] at hor
      simp only [Bool.false_eq_true, ↓reduceIte, how, bind_ok, hor, ↓reduceIte]

end TcpLayerTopHandshakeSynRecvDue
