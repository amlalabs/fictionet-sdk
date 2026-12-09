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
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.ListenSynWouldOweReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends find_for_congr_ok)

/-! # Steps on hosts whose rows read the same

`TcpRowsEquiv` hosts (every field equal and every slot reading the same row)
take the same reset checks, owe the same resets and tick a quiet open row the
same way: the lemmas here carry the equivalence across those steps. -/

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
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg :=
  TcpLayerRowWouldOweReset.eq_of_row mem sg (hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_)

theorem listen_syn_would_owe_reset_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) :
    Tcp.listen_syn_would_owe_reset mem a at_ sg mss =
      Tcp.listen_syn_would_owe_reset mem b at_ sg mss := by
  simp only [TcpEffect.Tcp.listen_syn_would_owe_reset_eq]
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at_]

theorem owe_with_ts_equiv
    {mem : memory.Memory M Bf Rn Rw Ow} {a b b' : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (howe : Tcp.owe_with_ts mem b ends reply tos hop ts_p ts_v ts_e = ok b') :
    ∃ a', Tcp.owe_with_ts mem a ends reply tos hop ts_p ts_v ts_e = ok a' ∧
      TcpRowsEquiv mem a' b' := by
  obtain ⟨hoved, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, hgen⟩ := hobs
  simp only [TcpEffect.Tcp.owe_with_ts_eq] at howe ⊢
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
  have hrun : TcpLayerTickRowForTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      current eff current := by
    unfold TcpLayerTickRowForTake.TickRun
    have hnot : ¬ ((current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :=
      fun h0 => h0.elim hnotWake hnotFar
    simp only [hnot, ↓reduceIte]
    have hlt : ¬ eff > current.now := by rw [hnow]; exact Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte]
  have hcl : TcpLayerTickRowForTake.stateClosed current.state = false := by
    cases hst : current.state <;> simp only [TcpLayerTickRowForTake.stateClosed]
    exact absurd hst hneClosed
  have htk := TcpLayerTickRowForTake.tick_row_for_take_spec mem after0 slot eff current current back hmut hrun
  rw [hcl] at htk
  refine ⟨TcpLayerTickRowForTake.raiseFlags current { after0 with rows := back (some current) },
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
      (hnotTw : current.reopen.from_tw = false) :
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

/-- When an open tick leaves slot `slot` in `LISTEN` (any state but `TIME-WAIT`,
so `time_wait_handoff` selects no listener) and the reset ring is full
and the listener would owe a reset (`ACK` or zero-MSS `SYN`), `Tcp.take_general`
answers `(.Untaken, after)`. -/
theorem take_general_open_listen_untaken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s0 after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {wr ow : Bool} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
      ok (some current))
    (hnotTw : current.incarnation.state ≠ .TimeWait)
    (hfull : after.owed_len = Slice.len ((owedLaw laws).view after.owed))
    (hwr : Tcp.row_would_owe_reset mem after slot sg = ok wr)
    (how : Tcp.listen_syn_would_owe_reset mem after slot sg decoded.options.mss = ok ow)
    (hor : (wr || ow) = true)
    (noKey : s0.cookies = none := by cookie_none) :
    Tcp.take_general mem s0 net bytes sy ce eff = ok (.Untaken, after) := by
  have view := (owedLaw laws).as_ref after.owed
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem after slot net
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss 0#u32
    current hrow hnotTw
  refine TcpLayerTakeGeneral.of_run mem (.kept hs0_clk hdec hseg hign (.row hfind htick
    (TcpEffect.open_cookie_listener_no_key mem _ _ _ _ _ _ _ (TcpLayerCookie.key_after_tick mem noKey htick)) ?_))
  cases wr with
  | true => exact .refused handoff view hfull hwr
  | false =>
    simp only [Bool.false_or] at hor
    subst hor
    exact .refusedSyn handoff view hfull hwr how

end TcpLayerTopHandshakeSynRecvDue

namespace TcpLayerTopHandshakeSynRecvDuePlus

theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

theorem synRecv_stay_not_due_of_timers {Bf Rn : Type} {row1 : conn.Conn Bf Rn} {eff : U64}
    (hwake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
      (min row1.timers.ack.val (min row1.timers.time_wait.val
        (min row1.timers.persist.val row1.timers.idle.val))))
    (hrto : row1.timers.retransmit = seq.FAR ∨ eff.val < row1.timers.retransmit.val)
    (hack : row1.timers.ack = seq.FAR ∨ eff.val < row1.timers.ack.val)
    (htw : row1.timers.time_wait = seq.FAR)
    (hpers : row1.timers.persist = seq.FAR ∨ eff.val < row1.timers.persist.val)
    (hidle : row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val) :
    ¬ (row1.timers.wake.val ≤ eff.val ∧ row1.timers.wake < seq.FAR) := by
  rintro ⟨hle, hlt⟩
  have hlt_val : row1.timers.wake.val < seq.FAR.val := hlt
  rw [hwake_eq, htw] at hle hlt_val
  rcases hrto with h1 | h1 <;> rcases hack with h2 | h2 <;>
    rcases hpers with h3 | h3 <;> rcases hidle with h4 | h4 <;>
    (try simp only [h1, h2, h3, h4] at hle hlt_val) <;> omega

/-- Every `SYN-RECEIVED` row matched to `inc` has `established inc.agreed inc.proto = false`. -/
theorem synRecv_established_false {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (hsr : row.state = .SynReceived) :
    established inc.agreed inc.proto = false := by
  have hph := matched.phase_eq
  unfold phase rowPhase at hph
  simp only [hsr] at hph
  cases he : established inc.agreed inc.proto
  · rfl
  · rw [he] at hph; simp at hph

end TcpLayerTopHandshakeSynRecvDuePlus
