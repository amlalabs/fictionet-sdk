import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Carried arrivals

The arrivals that keep the row table and their relation's witness: the path
probe notice, the decoded group arrival and the segment that does not decode
(the ICMP error is `TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus`), together with the bad-checksum fast-path
drop, ignored SYN, closed-port stateless reset, listener non-SYN / full-queue /
zero-MSS / passive-SYN accept, and the top-level `recordsPreserved_arrive_of_leaves`
router.
Each `_records` form is the arrival's obligation at a named witness
(`ArriveOblRecords`), from the step's `_with` form; each `_plus` form is the
obligation over the carried relation (`ArriveOblPlus`).
-/

/-! ## A state whose row table reads the same -/

/-- A records step to a state whose row table reads as the old one's, at the old witness. -/
theorem recordsStep_of_rowsSame {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (rowsEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l') (notBefore : NotBeforeInv deviceMtu mem laws s' cs l')
    (due : DueInv deviceMtu mem laws s' cs l') : RecordsStep mem laws config key cookieKey deviceMtu s cs s' l' :=
  ⟨cs, reads, rows, notBefore, due, fun hold => recordsInv_of_rows hold count rowsEq⟩

/-- An arrival whose every state reads the old row table at the old witness: its
obligation at the witness. -/
theorem arriveOblRecords_of_rowsSame {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key cookieKey deviceMtu (RowsSameAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr =>
    ⟨hr.1, recordsStep_of_rowsSame hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
      hr.2.2.2.2.2.2⟩) H

/-- The taken branch of `ArriveOblOver` at `Rel`: the arrival is answered `Done` and its
record is taken below. -/
def TakenOver (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) :
    Prop :=
  ∃ s' es, (tcpTakes mem).arrive s now b = ok (.Done, s') ∧ Rel s' (l ++ es) (h ++ [.below b]) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)

/-- A taken arrival meets its obligation through the taken branch. -/
theorem TakenOver.over {Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key cookieKey deviceMtu Rel s l h now b) : ArriveOblOver mem config key cookieKey deviceMtu Rel s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨.Done, s', arrived, trivial,
    Or.inl ⟨es, related, atTime, onTime, (fun held => by cases held), (fun _ up => by cases up)⟩⟩

theorem TakenOver.mono {Rel Rel' : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (f : ∀ s l h, Rel s l h → Rel' s l h)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TakenOver mem config key cookieKey deviceMtu Rel s l h now b) : TakenOver mem config key cookieKey deviceMtu Rel' s l h now b := by
  obtain ⟨s', es, arrived, related, atTime, onTime⟩ := H
  exact ⟨s', es, arrived, f _ _ _ related, atTime, onTime⟩

/-- A taken arrival with its records step at every witness is carried. -/
theorem TakenOver.plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      TakenOver mem config key cookieKey deviceMtu
        (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
          RecordsStep mem laws config key cookieKey deviceMtu s cs s' l') s l h now b) :
    TakenOver mem config key cookieKey deviceMtu (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact (step cs reads rows notBefore due).mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records)

/-! ## Named-record `RecordsInv` step helpers and closed/listen slot discharges -/

/-- `recordsInv_step` when `cs'` agrees with `cs` on every named record `n ∈ names (toHostLog l)`
other than `slotRecordId at_ row` (as in normalized `cs'` witnesses). -/
theorem recordsInv_step_named {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (cs_rest : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n ∨ cs' n = [])
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (at_rec : LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords deviceMtu (runsLaw laws) row' (cs' (slotRecordId at_ row')))
    (ends : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs' (slotRecordId at_ row')) := by row_end_kept) :
    RecordsInv deviceMtu laws s' cs' := by
  refine .of ?_ ?_ <;> intro j r hs' <;> by_cases hj : j = at_
  · subst hj
    obtain rfl := slotSome_eq_of_row hs' at_row
    exact at_rec (hold.last slot)
  · obtain ⟨n, hn, hlt, hr⟩ := hs'
    rw [other j hj] at hr
    have hs : SlotSome mem s j r := ⟨n, by rw [← count]; exact hn, hlt, hr⟩
    by_cases hft : HasFourTuple r.state
    · obtain ⟨inc0, -, hm0, -⟩ :=
        (hrows.connected hs hft).matched
      rw [cs_other _ (TcpLayerTopFrameHost.other_id_ne j r hj) hm0.in_names]
      exact hold.records j r hs
    · exact LastRecords.of_not_four hft
  · subst hj
    obtain rfl := slotSome_eq_of_row hs' at_row
    exact ends (hold.row_end slot)
  · obtain ⟨n, hn, hlt, hr⟩ := hs'
    rw [other j hj] at hr
    have old := hold.ends j r ⟨n, by rw [← count]; exact hn, hlt, hr⟩
    rcases cs_rest _ (TcpLayerTopFrameHost.other_id_ne j r hj) with same | empty
    · rw [same]; exact old
    · rw [empty]; exact old.of_empty

theorem latest_snoc_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max (callTime now) (r.latest l)) = max (callTime now) (r.latest l)
  omega

/-! ## Speculative `recv_buffer` free-space copy and general decode-fail arrivals -/

/-- `RowRecords` is unchanged by replacing `row.recv_buffer` with `r_buf`. -/
theorem rowRecords_replace_recv_buf {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf} {inc : Inc Msg}
    (h : RowRecords deviceMtu (runsLaw laws) row inc) :
    RowRecords deviceMtu (runsLaw laws) { row with recv_buffer := r_buf } inc :=
  TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := []) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl
    id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `LastRecords` is unchanged by replacing `row.recv_buffer` with `r_buf`. -/
theorem lastRecords_replace_recv_buf {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf}
    {L : List (Inc Msg)} (h : LastRecords deviceMtu (runsLaw laws) row L) :
    LastRecords deviceMtu (runsLaw laws) { row with recv_buffer := r_buf } L :=
  h.of_kept (fun _ _ r => rowRecords_replace_recv_buf r)

/-- `RecordsInv` is preserved when slot `at_` has `row.recv_buffer` replaced by `r_buf` with the same
unread octets. -/
theorem recordsInv_replace_recv_buf {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {r_buf : ring.Ring Bf}
    (hold : RecordsInv deviceMtu laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with recv_buffer := r_buf }))
    (len : r_buf.len = row.recv_buffer.len)
    (bytes : ∀ k, k < row.recv_buffer.len.val →
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k) :
    RecordsInv deviceMtu laws s' cs :=
  recordsInv_step hold count other (fun _ _ => rfl) slot at_row lastRecords_replace_recv_buf
    (fun old => old.of_bytes len bytes rfl rfl rfl id rfl)

/-! ## Ignored SYN (`syn_ignored = ok true`) and closed-port untaken / reset arrivals -/

private theorem be32_layer_spec (bytes : Slice U8) (at' : Usize) (hlt : at'.val + 4 ≤ bytes.val.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val =
        (bytes.val[at'.val]'(by omega)).val * 16777216 +
        (bytes.val[at'.val + 1]'(by omega)).val * 65536 +
        (bytes.val[at'.val + 2]'(by omega)).val * 256 +
        (bytes.val[at'.val + 3]'(by omega)).val := by
  have heq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
  rw [heq]
  have hlt' : at'.val + 4 ≤ bytes.length := hlt
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  refine ⟨w, hw, ?_⟩
  have hget : ∀ (k : Nat) (hk : k < bytes.val.length), (bytes.val[k]!).val = (bytes.val[k]'hk).val :=
    fun k hk => by rw [getElem!_pos bytes.val k hk]
  rw [hwv, hget at'.val (by omega), hget (at'.val + 1) (by omega),
    hget (at'.val + 2) (by omega), hget (at'.val + 3) (by omega)]
  omega

theorem take_falls_to_general_of_syn (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (hsyn : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
    ∃ eff, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem { s with clock := eff } net bytes syns false eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  refine ⟨eff, hclk, ?_⟩
  simp only [TcpEffect.Tcp.take_eq]
  rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
  rw [TcpLayerTakeGeneralLooked.take_general_eq_looked mem { s with clock := eff } eff net bytes syns
    false rfl]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hblen : 20 ≤ bytes.val.length := by
      have : (Slice.len bytes).val ≥ 20 := by scalar_tac
      simpa [Slice.len_val] using this
    obtain ⟨w0, hw0, _⟩ := be32_layer_spec bytes 0#usize (by change 0 + 4 ≤ bytes.val.length; omega)
    obtain ⟨seqw, hseqw, _⟩ := be32_layer_spec bytes 4#usize (by change 4 + 4 ≤ bytes.val.length; omega)
    obtain ⟨ackw, hackw, _⟩ := be32_layer_spec bytes 8#usize (by change 8 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w3, hw3, hw3v⟩ := be32_layer_spec bytes 12#usize (by change 12 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w4, hw4, _⟩ := be32_layer_spec bytes 16#usize (by change 16 + 4 ≤ bytes.val.length; omega)
    rw [hw0, bind_ok]
    obtain ⟨i1, hi1, -, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    rw [hi1, bind_ok]; simp only [lift, bind_ok]
    rw [hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok]
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    rw [hi3, bind_ok]
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    rw [hi4, bind_ok, hw4, bind_ok]
    have hdo_le : (UScalar.cast .Usize i3).val ≤ 15 := by
      rw [UScalar.cast_val_eq]
      have : i3.val ≤ 15 := by
        rw [hi3v, Nat.shiftRight_eq_div_pow]
        have : w3.val < 2 ^ 32 := by scalar_tac
        have : (28#i32 : I32).toNat = 28 := rfl
        rw [this]; omega
      exact le_trans (Nat.mod_le _ _) this
    obtain ⟨hlen, hhlen, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by
        have := usize_max_ge_40; scalar_tac))
    rw [hhlen, bind_ok]
    have hfl_syn : ((UScalar.cast .U8 (i4 &&& 255#u32)).val &&& 2) ≠ 0 := by
      have hb13 : (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := hsyn hblen
      have hb12 : (bytes.val[12]'(by omega)).val < 256 := by scalar_tac
      have hb13lt : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      have hb14 : (bytes.val[14]'(by omega)).val < 256 := by scalar_tac
      have hb15 : (bytes.val[15]'(by omega)).val < 256 := by scalar_tac
      have hi4_eq : i4.val = (bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val := by
        have hw3v' : w3.val =
            (bytes.val[12]'(by omega)).val * 16777216 +
            (bytes.val[13]'(by omega)).val * 65536 +
            (bytes.val[14]'(by omega)).val * 256 +
            (bytes.val[15]'(by omega)).val := hw3v
        rw [hi4v, Nat.shiftRight_eq_div_pow]
        have h16 : (16#i32 : I32).toNat = 16 := rfl
        rw [h16, hw3v']; omega
      have hcast_eq : (UScalar.cast .U8 (i4 &&& 255#u32)).val = (bytes.val[13]'(by omega)).val := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have h255 : (255#u32 : U32).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, hi4_eq]
        have hmod : ((bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val) % 256 =
            (bytes.val[13]'(by omega)).val := by omega
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256, hmod]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      rwa [hcast_eq]
    have hmask :
        ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) |||
          arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      apply UScalar.eq_of_val_eq
      simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
    rw [hmask]
    have hne : ((UScalar.cast .U8 (i4 &&& 255#u32)) &&& 247#u8) ≠ arrive.ACK := by
      intro heq
      have hbit := congrArg (fun x : U8 => x.val.testBit 1) heq
      simp only [UScalar.val_and, Nat.testBit_and, arrive.ACK_eq] at hbit
      have h247 : (247#u8 : U8).val.testBit 1 = true := by decide
      have h16 : (16#u8 : U8).val.testBit 1 = false := by decide
      rw [h247, Bool.and_true, h16] at hbit
      apply hfl_syn
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 1
      · subst hk; rw [hbit]; rfl
      · have : (2 : Nat).testBit k = false := by
          cases k with
          | zero => decide
          | succ k' =>
            cases k' with
            | zero => exact False.elim (hk rfl)
            | succ k'' =>
              exact Nat.testBit_lt_two_pow (by
                calc 2 < 2 ^ 2 := by decide
                _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
    simp [hne]
  · simp only [h20, ↓reduceIte]


theorem flag_test_iff_bit (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

/-! ## Passive-SYN accept (`LISTEN + SYN -> SYN-RECEIVED`, `user.Conn.accept_syn`) -/

private theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

private theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

theorem rtoAfter_estimate_append {M : Type} (p : RtoProfile) (a : Agreed)
    (tr es : List (Entry M))
    (h : ∀ e ∈ es, (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) :
    (rtoAfter p a (tr ++ es)).estimate = (rtoAfter p a tr).estimate := by
  induction es generalizing tr with
  | nil => simp
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
      ih (tr ++ [e]) (fun e' hm => h e' (List.mem_cons_of_mem e hm)),
      rtoAfter_estimate_snoc p a tr e he.1 he.2]

theorem deferredRtoOrigin_snoc_received_none {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

/-! ## Non-process-drop (`SYN-SENT` `dropSilent`) records preservation -/

/-- `RowRecovery` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowRecovery_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (old : RowRecovery row inc)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery { row with now := eff, owes := ow } inc' := by
  have hne : x.d.action ≠ .process := TcpLayerTopHandshakeSynSentDropSpec.ne_process_of_drop hact
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hsnd : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed (proj (entries inc.log))
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    unfold acksNew
    rw [hsnd, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
    unfold isDuplicateAck
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have heo_eq : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [TcpLayerTopRowRecovery.proj_snoc_received, heo_eq]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hpos_eq : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopRowRecovery.proj_snoc_received, heo_eq, hdef_eq]
  have hord_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.received x m]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef_eq]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some s => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        rw [TcpLayerTopHandshakeSynSentDropSpec.stalledSince_snoc_drop hact inc.agreed
          (entries inc.log) m z (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)]
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hpos
    rw [retransmissionTimeouts_snoc_received, hpos_eq, hpos]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  refine TcpLayerTopRowRecovery.rowRecovery_frame old
    [] (by rr_parts_by [])
    [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_nosent hag [.received x m] hlog (by simp)) ?_
  rr_fields
  case timer_start =>
    exact old.timer_start.of_append hag hlog (by simp [List.takeWhile, Entry.isReaction]) id rfl rfl rfl rfl rfl rfl
      (.arrival (TcpLayerTopDataArriveRfcCore.acksNew_false_of_ne_process _ _ _ hne) (by simp))
  case hold_start =>
    exact (old.hold_start.arrival hag hlog (fun echo => hne echo.1) (by simp) (by simp)).of_same id
      rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl
  case r1 =>
    exact old.r1.append_calm id rfl rfl rfl rfl rfl rfl rfl rfl rfl id hag hlog
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact hsnd)
        (fun x' m' h hp => by cases h; exact hne hp.2) hdef_eq
        (fun y hy => ⟨by rw [hpos_eq]; exact hy, hord_eq y hy⟩))
      (by simp) (by simp)
      (fun pa => by
        rw [hproto, hag, TcpLayerTopDataArriveRfcCore.probesAnswered_snoc_nonProcess _ _ _ hne] at pa
        exact pa)
      (fun s => by
        rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]; exact s)
      (by rw [hproto]; simp [ourSyns, txs, List.filterMap_append, Event.tx?])
  case newreno_sync =>
    exact fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
  case limited_sync =>
    exact fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
  case retrans_origin_sync =>
    exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
  case rto_sync =>
    exact fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
  case handoff_sync =>
    exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag, hlog, hdef_eq, hpos_eq, hcnt_eq _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
  case syn_resent_timeout =>
    exact TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case karn_unsampled =>
    exact TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old.karn_unsampled id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h)
  case rto_est_sync =>
    exact TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by rw [hag, hlog]; exact rtoAfter_estimate_snoc _ _ _ _ (fun _ _ h => by cases h) (fun _ h => by cases h))
  case last_send_sync =>
    exact TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
  case deferred_origin =>
    exact fun f => (old.deferred_origin f).snoc_received rfl rfl rfl rfl rfl rfl hag
        hlog hdef_eq
  case flight_cover =>
    exact TcpLayerTopRowRecovery.flightCover_of_same old.flight_cover id rfl rfl hag
        ⟨_, hlog⟩
  case resent_sync =>
    exact old.resent_sync.received_same (es := []) id rfl rfl rfl rfl Iff.rfl hag
        (by rw [hlog, List.append_nil]) (fun _ => by rw [List.append_nil]) (by rw [List.append_nil])
        (fun _ => by rw [hsnd]) hno_ack
  case dup_idle =>
    exact fun hf hu => by
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact old.dup_idle hf hu
  case fast_gate =>
    exact old.fast_gate.snoc_fst id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hag
        hlog (TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack)
        (fun _ _ h => by cases h) (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
          exact he)
  case spec_round =>
    exact TcpLayerTopRowRecovery.specRound_append_kept old.spec_round id rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hag hlog
      (fun he => by
        rw [hag, hproto, TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
        exact he)
      (fun hep => by
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        exact hep)
      (by simp)
  case recover_cover =>
    exact TcpLayerTopRowRecovery.RecoverCover.of_same old.recover_cover id rfl rfl rfl hag _ hlog (by simp)
  case go_back =>
    exact TcpLayerTopRowRecovery.GoBackCover.of_same old.go_back id rfl hag _ hlog (by simp)
  case go_back_pending =>
    exact TcpLayerTopRowRecovery.GoBackPending.of_same old.go_back_pending id rfl hag _
        hlog (by simp) (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
        (.of_received_nonProcess hag hlog (.inl hact))
  case iw_count =>
    exact old.iw_count.of_same id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TcpLayerTopRowIwFrames.iwLogKept_snoc_np hne hag hlog)
  case lt_credit =>
    exact old.lt_credit.of_same id rfl (TcpLayerTopRowIwFrames.ltLogKept_snoc_np hne hag hlog)

/-- `RowReads` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowReads_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (old : RowReads deviceMtu row inc)
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowReads deviceMtu { row with now := eff, owes := ow } inc' := by
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hd : demandedReply inc.agreed inc.proto x = none := by
    unfold demandedReply; rw [hact]
  have howed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto := by
    rw [hag, hproto, TcpLayerTopHandshakePreEstRxTrace.owedReplies_snoc_rx]
    have hnot : x.d.action ≠ .process := by rw [hact]; decide
    simp [TcpProtoSpec.owedStep, hact, hd, settleOwed_of_not_process _ hnot]
  refine TcpLayerTopRowReads.RowReads.frame old []
    (by parts_same)
    []
    (by xparts_same)
    [.challenge]
    (fun o ho => by
      obtain rfl := List.mem_singleton.mp ho
      exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hlog)
    [.SynSent]
    (TcpLayerTopRowReads.state_mem_single hss) ?_
  reads_rest
  case syn_sent =>
    have oldF := old.syn_sent
    intro st
    exact TcpLayerTopRowReads.synSent_of_same oldF id id rfl rfl rfl rfl rfl rfl rfl
        (fun ho => by rw [howed]; exact ho) rfl rfl hle rfl rfl rfl
        (fun hb t => by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]; exact hb t)
        rfl rfl
        (fun hos => TcpLayerTopRowReads.ourSynIss_of_same hos rfl rfl
          (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]))
        rfl rfl id id id (fun _ => id) st
  case probe_sync =>
    have hold := old.probe_sync
    exact TcpLayerTopRowReads.probeSync_of_same hold rfl rfl rfl (by
        unfold TcpLayerTopRowReads.effProbeAny
        rw [hag, hproto, TcpProtoSpec.Progress.withPrefix_append, List.any_append]
        simp)
  case synack_head =>
    intro four ntw
    exact (fun hdh => by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at hdh ⊢
      rw [hag, hproto]
      exact TcpLayerTopRowSynUnacked.head_snoc_received (fun hd' => by rw [hd] at hd'; cases hd') hdh) (old.synack_head four ntw)
  case seat_reads =>
    have o := old.seat_reads
    exact TcpLayerTopRowReads.seatReads_of_append o rfl rfl rfl rfl rfl rfl id rfl hag _ hlog (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
  case first_syn_ack =>
    exact TcpLayerTopRowReads.firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl
      (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])

/-- `RowRecords` preserved across a `SYN-SENT` `dropSilent` arrival (`x.d.action = .dropSilent`). -/
theorem rowRecords_synSent_drop {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (h : RowRecords deviceMtu (runsLaw laws) row inc)
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu (runsLaw laws) { row with now := eff, owes := ow } inc' :=
  ⟨rowRecovery_synSent_drop (flag := flag) eff ow h.1 hact hag hlog,
   rowReads_synSent_drop eff ow h.2.1 hss hle hact hag hlog,
   h.2.2.1.of_append (TcpLayerTopRowPath.RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   h.2.2.2.of_same_hist id rfl
     (fun _ => by
       rw [hag, hlog]
       exact TcpLayerTopRowSack.sackedBlocks_append inc.agreed (entries inc.log) [.received x m]
         (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
         (fun e he x' m' heq => by
           rw [List.mem_singleton] at he; subst he; cases heq; rw [hact]; exact nofun))
     rfl le_rfl rfl
     (TcpLayerTopRowSack.FirstOwed.frame_drop h.2.2.2.first_owed id id rfl rfl id
       (fun _ => le_rfl) rfl rfl rfl hag hlog (by rw [hact]; exact nofun))
     (fun four => by
       rw [hag, hlog, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ (by rw [hact]; exact nofun)]
       exact h.2.2.2.sack_dups_le four)
     (Nat.le_refl _)⟩

/-- `LastRecords` preserved across a `SYN-SENT` `dropSilent` arrival. -/
theorem lastRecords_synSent_drop {row : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (h : LastRecords deviceMtu (runsLaw laws) row (init ++ [inc]))
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hsnd : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    LastRecords deviceMtu (runsLaw laws) { row with now := eff, owes := ow } (init ++ [inc']) :=
  h.of_snoc
    (fun hr => rowRecords_synSent_drop (flag := flag) eff ow hr hss hle hact hag hlog)
    (fun _ _ waiting => by
      change row.state = .FinWait2 at waiting
      rw [hss] at waiting
      cases waiting)
    (fun r => r.of_received rfl rfl rfl rfl rfl id hag hlog hsnd)
    (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive hlog))

/-! ## General transport target classification and top-level `recordsPreserved_arrive_of_leaves` -/

/-- The slot found by `Tcp.find_for` on any decoded and admitted transport arrival across all
connection phases. -/
inductive ArriveTarget (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop where
  | closedPort (find : Tcp.find_for mem host net sp dp = ok none)
  | listen (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .Listen)
  | synSent (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynSent)
  | synReceived (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynReceived)
  | openData (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : IsOpenDataState row.state)
  | closing (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : IsClosingState row.state)

/-- Native lookup classification for any decoded transport segment across all connection states. -/
theorem arrive_transport_target {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log) :
    ArriveTarget mem host net sp dp := by
  obtain ⟨count, countRead, _⟩ := rows.count_ok
  obtain ⟨found, find, selected, _⟩ := find_for_spec laws.rows host count countRead net sp dp
  cases found with
  | none => exact .closedPort find
  | some slot =>
    obtain ⟨row, atSlot, matching⟩ := selected slot rfl
    cases state : row.state with
    | Closed =>
      rcases matching with connection | ⟨listener, _⟩
      · exact False.elim (by simpa [state, HasFourTuple] using connection.1)
      · exact False.elim (by simpa [state] using listener.1)
    | Listen => exact .listen slot row find atSlot state
    | SynSent => exact .synSent slot row find atSlot state
    | SynReceived => exact .synReceived slot row find atSlot state
    | Established | FinWait1 | FinWait2 | CloseWait =>
      exact .openData slot row find atSlot (by simp [state, IsOpenDataState])
    | Closing | LastAck | TimeWait =>
      exact .closing slot row find atSlot (by simp [state, IsClosingState])

end

#print axioms recordsStep_of_rowsSame
#print axioms arriveOblRecords_of_rowsSame
#print axioms recordsInv_step_named
#print axioms rowRecords_replace_recv_buf
#print axioms lastRecords_replace_recv_buf
#print axioms recordsInv_replace_recv_buf
#print axioms rowRecovery_synSent_drop
#print axioms rowReads_synSent_drop
#print axioms rowRecords_synSent_drop
#print axioms lastRecords_synSent_drop
#print axioms arrive_transport_target
end TcpLayerTopRowsInvPlusArrive
