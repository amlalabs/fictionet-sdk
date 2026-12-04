import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx
import TcpLayer.Lemmas.Row.Sack.Merge
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel
import TcpLayer.Lemmas.Close.Arrive.Common
import TcpLayer.Lemmas.Close.Arrive.Spec
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
/-! # Row records across the TIME-WAIT stay, reset and reopen (`TcpLayerTopRowsInvPlusTwRecords`)

The records lemmas the TIME-WAIT finishers (`TcpLayerTopCloseArriveTimeWait`,
`TcpLayerTopCloseArriveReopen`) conclude with, below those finishers so they can
name the records step of the witness they prove the arrival at:

1. pure log helpers for idle and closing transitions;
2. **TIME-WAIT stay** (`TwStayRel`): `rowRecovery_tw_stay`, `rowReads_tw_stay`,
   `rowRecords_tw_stay`, `lastRecords_tw_stay`, `recordsInv_tw_stay`;
3. **TIME-WAIT reset** (`TwResetRel`): `lastRecords_tw_reset`, `recordsInv_tw_reset`;
4. **TIME-WAIT reopen -> SYN-RECEIVED**: `rowRecords_tw_reopen`, `lastRecords_tw_reopen`,
   `recordsInv_tw_reopen` and their pieces.

They stay in the namespace `TcpLayerTopRowsInvPlusClose`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

/-! ## Shared pure log helpers for idle / closing transitions -/

section PureLogHelpers

theorem closeEntries_snoc_entry {M : Type} (xs : List (Ev M)) (e : Entry M) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.cons_append, entries, ih]

theorem closeLt32_ofNat {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

theorem closeLt32_ofNat_le {a b : Nat}
    (h : lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true)
    (hd : a - b < 2147483648) (hab : b ≤ a) : False := by
  rw [TcpLayerArrive.lt32_nat] at h
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq] at h
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at h
  omega

/-- Every `TIME-WAIT` row matched to `inc` has `established inc.agreed inc.proto = true`. -/
theorem established_of_timeWait_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    established inc.agreed inc.proto = true := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  have ⟨_, _, hlast, hrmi⟩ := hact
  obtain ⟨huna_max, -, -, -, -, -, -, hiss_lt_una, -⟩ :=
    TcpLayerTopCloseArriveCommon.timeWait_send_facts hR hRows hNb hact htw
  obtain ⟨rs, hrs, _⟩ := hrmi.rcv_sync h4t hnss
  have hinc_mem := List.mem_of_getLast? hlast
  obtain ⟨_, _, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hrs] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  simp [established, hpeer, hack, hiss_lt_una]

/-- `rtoStep` modifies `.estimate` only on `.rtt` or `.rttCleared`. -/
theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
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

/-- Appending any entry other than `.rtt` and `.rttCleared` preserves `(rtoAfter p a tr).estimate`. -/
theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

/-- Appending a list of entries containing neither `.rtt` nor `.rttCleared` keeps `.estimate`. -/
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

/-- With `SND.UNA` unchanged across `.received x`, `acksNew` is `false`. -/
theorem acksNew_false_of_una_eq (a : Agreed) (p : List Event) (x : Rx)
    (huna : (sndState a (p ++ [.received x])).una = (sndState a p).una) :
    acksNew a p x = false := by
  unfold acksNew
  rw [huna, TcpLayerArrive.lt32_nat]
  simp

/-- With nothing outstanding (`una = nxt`), `isDuplicateAck` is `false`. -/
theorem isDuplicateAck_false_of_idle (a : Agreed) (p : List Event) (x : Rx)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  simp [hidle]

/-- When `una = nxt`, `earliestOutstanding` is `none`. -/
theorem earliestOutstanding_none_of_idle (a : Agreed) (p : List Event)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    earliestOutstanding a p = none := by
  unfold earliestOutstanding
  cases h : (sndState a p).iss with
  | none => simp [h]
  | some _ => simp [h, hidle]

/-- With nothing outstanding before `.received x m` and `deferredRtoOrigin = none`,
`deferredRtoOrigin` remains `none`. -/
theorem deferredRtoOrigin_snoc_received_none (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

/-- With nothing outstanding before `.received x m`, `dupAcks` does not grow. -/
theorem dupAcks_snoc_received_idle (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hidle : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una) :
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr := by
  have hno_ack := acksNew_false_of_una_eq a (proj tr) x huna
  have hno_dup := isDuplicateAck_false_of_idle a (proj tr) x hidle
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hno_ack, hno_dup]

/-- Appending `.sent tx more` keeps `deferredRtoOrigin` unchanged. -/
theorem deferredRtoOrigin_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.sent tx more` keeps `dupAcks` unchanged. -/
theorem dupAcks_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    dupAcks a (tr ++ [.sent tx more]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending an empty-payload `.sent tx more` (such as `<RST>`) keeps `limitedSent` unchanged. -/
theorem limitedSent_snoc_sent_empty (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    limitedSent a (tr ++ [.sent tx more]) = limitedSent a tr := by
  have doct : newOctets a (proj tr) tx.seg = 0 := by
    unfold newOctets
    rw [hdata]
    split <;> rfl
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> omega

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged. -/
theorem lossEpisode_fst_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> (try split) <;> (try split) <;> simp_all

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged when `none`. -/
theorem lossEpisode_fst_snoc_sent_none (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hnone : (lossEpisode a tr).1 = none) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = none := by
  rw [lossEpisode_fst_snoc_sent, hnone]

/-- Appending `.sent tx more` keeps `rtoRecoveryPoint` unchanged. -/
theorem rtoRecoveryPoint_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    rtoRecoveryPoint a (tr ++ [.sent tx more]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.received x` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    effProbeAny a (p ++ [.received x]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, Event.received x)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.received x]
  rw [hw, List.any_append]
  simp

/-- Appending `.sent tx` with `isEffProbe a p tx.seg = false` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_sent_nonProbe (a : Agreed) (p : List Event) (tx : Tx)
    (hnp : isEffProbe a p tx.seg = false) :
    effProbeAny a (p ++ [.sent tx]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.sent tx]) = withPrefix p ++ [(p, Event.sent tx)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.sent tx]
  rw [hw, List.any_append]
  simp [hnp]

/-- An empty-payload segment (such as `<RST>`) is never an effective zero-window probe. -/
theorem isEffProbe_false_of_empty (a : Agreed) (p : List Event) (seg : Segment)
    (hdata : seg.data = []) :
    isEffProbe a p seg = false := by
  unfold isEffProbe
  rw [hdata]
  rfl

/-- Appending `.received x m` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_received (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    lastTextSendAt (tr ++ [.received x m]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_received]
  have htx : txs (proj tr ++ [.received x]) = txs (proj tr) := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx]

/-- Appending `.sent tx more` with `tx.seg.data = []` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_sent_empty (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_sent]
  have htx : txs (proj tr ++ [.sent tx]) = txs (proj tr) ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx, List.filter_append]
  simp [hdata]

/-- Appending `.received x` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  simp [ourSyns, txs, List.filterMap_append, Event.tx?]

/-- Appending non-SYN `.sent tx` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_sent_nonSyn (p : List Event) (tx : Tx)
    (hsyn : tx.seg.header.flags.syn = false) :
    ourSyns (p ++ [.sent tx]) = ourSyns p := by
  have htx : txs (p ++ [.sent tx]) = txs p ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  simp [ourSyns, htx, List.filter_append, Segment.isSyn, hsyn]

/-- `SackBoardInv` (`RunsInv`) with equal bounds forces `len.val = 0`. -/
theorem runs_len_zero_of_eq {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {u : Nat}
    (h : TcpLayerSackInv.RunsInv lwE r u u) : r.len.val = 0 := by
  obtain ⟨hlen_le, hapart, hwithin⟩ := h
  cases hb : TcpLayerSackInv.boardOf (lwE.view r.rows) r.len with
  | nil =>
    have hblen : (TcpLayerSackInv.boardOf (lwE.view r.rows) r.len).length = r.len.val := by
      simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
      exact Nat.min_eq_left hlen_le
    rw [hb] at hblen
    exact hblen.symm
  | cons x rest =>
    exfalso
    rw [hb] at hapart
    have hx := hwithin x (by rw [hb]; exact List.mem_cons_self)
    cases rest with
    | nil =>
      have hlt : x.1 < x.2 := hapart
      omega
    | cons _ _ =>
      have hlt : x.1 < x.2 := hapart.1
      omega

end PureLogHelpers

/-! ## TIME-WAIT stay (`TwStayRel`) -/

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecovery` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecovery_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val) :
    RowRecovery c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu'_p : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    change (sndState inc.agreed (inc.proto ++ [.received x])).una = (sndState inc.agreed inc.proto).una
    rw [hu', hu]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu'_p
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [stay.send_max, stay.send_una, huna_max]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle_append hag hent (by simp)
        (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
        ((old.handoff_sync h4t huna_max).2 (oldHandoff htw))
        (Nat.le_of_eq (by rw [stay.send_max, stay.send_una, huna_max]))
        (by rw [stay.retrans]; exact oldHandoff htw)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_tw stay.state
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_tw stay.state
      newreno_sync := fun _ hsyn => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hnre : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent, newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
          simp
        rw [hnre, stay.congestion, stay.send_una, stay.send_max]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc'.agreed (entries inc'.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent, limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent, lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent, dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu'_p] at hdup
        rw [hlim, stay.send_cold]
        exact old.limited_sync h4t hest hlep hda
      rto_sync := fun _ hsyn rp hrp => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hrto : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto] at hrp
        rw [stay.congestion, stay.send_una, stay.send_max]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c'.retrans.first_handoff = .None := by rw [stay.retrans]; exact hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef' : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef'⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [stay.state]; exact conn.State.noConfusion)
      karn_unsampled := karnUnsampled_snoc old.karn_unsampled (fun _ => h4t) (by rw [stay.agreed]) stay.karn
        stay.send_una stay.send_max hag hent (fun _ _ h => by cases h)
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) stay.rtt
        (by rw [hag, hent, rtoAfter_estimate_snoc _ _ _ _ (fun _ _ h => by cases h)
              (fun _ h => by cases h)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by rw [hent, lastTextSendAt_snoc_received] at ht0; exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        DeferredOriginRowInv.of_timeWait
          stay.state
          (by rw [stay.retrans]; exact hfh0)
          (by
            rw [hag, hent]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (old.deferred_origin h4t).syn_prefix_sync
              (deferredRtoOrigin_snoc_received_none inc.agreed _ x m
                (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
                ((old.handoff_sync h4t huna_max).2 hfh0)))
          ((old.deferred_origin h4t).idle_probe_far.of_same (fun _ => h4t) stay.send_una
            stay.send_max stay.send_iss stay.send_window (by rw [stay.retrans])
            (by rw [stay.retrans]))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [stay.send_una, stay.send_max, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [stay.retrans, oldHandoff htw] at hd; cases hd
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_kept_not_fast old.fast_gate (fun _ => h4t)
        (by rw [stay.state, htw]) stay.send_next stay.send_max (by rw [stay.congestion])
        (by rw [stay.congestion]) (by rw [stay.agreed])
        (fun hl => hl.of_bit (by rw [stay.send_cold]) stay.cold_lim_eq)
        (by
          rw [stay.congestion]
          exact TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
            (congrArg UScalar.val huna_max))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        rw [hag, hent, dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu'_p]
        exact old.dup_idle h4t huna_max)
      spec_round := by
        intro _ _ _ fast
        rw [stay.congestion] at fast
        exact (TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
          (congrArg UScalar.val huna_max) fast).elim
      resent_sync := old.resent_sync.received_idle (fun _ => h4t) stay.send_iss stay.send_una
        stay.send_max (by rw [stay.send_cold]) (by rw [stay.congestion])
        (Nat.le_of_eq (by rw [huna_max])) hag (by rw [hent]) (fun _ h => by cases h) hno_ack }

/-- `RowReads` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowReads_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hnow_le : row.now.val ≤ now1.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val))
    (huna_max : row.send.una = row.send.max)
    (notTimeout : row.congestion.recovery ≠ .Timeout) :
    RowReads c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent, proj_snoc_received]
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases stay.alive with ⟨_, _, hz, _, _, _⟩ | ⟨_, hsame, _, _, _⟩
    · exact hz
    · rw [hsame]; exact old.tw_probes_zero htw
  have hst_eq : c'.state = row.state := stay.state.trans htw.symm
  -- A row staying in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single (hst_eq.trans htw)) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_same old.fin_past_iss (fun _ => four_of_timeWait htw) stay.send_fin
      stay.send_iss stay.send_max
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same old.cwnd_le_largest hst_eq stay.congestion
  case cwnd_floor =>
    exact TcpLayerTopRowReads.cwndFloor_of_same old.cwnd_floor hst_eq stay.congestion
      stay.send_una stay.send_iss (by rw [stay.retrans])
  case mss_pos =>
    exact mssPos_of_same old.mss_pos hst_eq stay.congestion
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same old.fast_recover_lt_ru hst_eq stay.agreed stay.congestion
      stay.ecn_red
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [stay.congestion]; exact notTimeout)
  case fast_una_le =>
    exact fastUnaLe_of_kept old.fast_una_le hst_eq (by rw [stay.congestion])
      (by rw [stay.congestion]) (by rw [stay.send_una])
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact fun _ off => by
      rw [stay.agreed] at off
      rw [stay.ece_off off]
      exact old.ecn_off_quiet (four_of_timeWait htw) off
  case ecn_may_mark =>
    exact ecnMayMark_of_mono old.ecn_may_mark hst_eq
      (by rw [stay.agreed])
      (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion))
      (fun hm => by rw [hproto]; exact hmay hm)
  case tw_no_handoff =>
    exact twNoHandoff_of_same old.tw_no_handoff hst_eq
      (by rw [stay.retrans])
  case challenge_sync =>
      rw [hag, hent]
      rcases hchal with hsame | hexact
      · exact challengeSync_of_append old.challenge_sync hst_eq (stay.now ▸ hnow_le) hsame
      · intro _; exact hexact
  case probe_sync =>
    exact probeSync_of_same old.probe_sync hst_eq
      (by rw [stay.retrans]) stay.probe_answered
      (by rw [hag, hproto, effProbeAny_snoc_received])
  case shift_off =>
    exact shiftOff_of_same old.shift_off (stay.state.trans htw.symm)
      (by rw [stay.agreed]) (by rw [stay.agreed])
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [stay.send_una, stay.send_max]; exact huna_max)
  case closing_tw_early =>
    exact fun _ => by rw [stay.early]; exact old.closing_tw_early (Or.inr htw)

/-- `RowRecords` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RowRecords lwE c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hfour := four_of_timeWait htw
  have historyEmpty : sackedBlocksSinceRto inc.agreed (entries inc.log) = [] :=
    old.2.2.2.hist_nil_of_una_eq_max hfour (by rw [huna_max])
  refine ⟨rowRecovery_tw_stay old.1 old.2.1.tw_no_handoff htw stay hest huna_max hiss_max
      old.2.1.fast_una_le hu hnxt hu' hlast_send,
    rowReads_tw_stay old.2.1 htw stay hnow_le hmay hchal huna_max
      (old.1.resent_sync.not_timeout (four_of_timeWait htw)
        (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))),
    RowPathCong.of_idle (fun _ => stay.state),
    old.2.2.2.of_hist_nil (fun _ => hfour) (by rw [stay.sacked]) (fun _ => historyEmpty) ?_
      (TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [stay.send_una, stay.send_max, huna_max]))⟩
  intro _
  have agreed : inc'.agreed = inc.agreed := rfl
  rw [hent, agreed, sackedBlocksSinceRto_snoc, historyEmpty]
  unfold sackHistStep
  dsimp only
  rw [show proj (entries inc.log) = inc.proto from rfl]
  split
  · rw [List.nil_append]
    apply List.filter_eq_nil_iff.mpr
    intro block member
    rw [hu', huna_max]
    split at member
    · have valid := (List.mem_filter.mp member).2
      simp only [Bool.and_eq_true] at valid
      rw [hnxt] at valid
      rw [TcpLayerTopRowSackMerge.lt32_ofNat_false_of_le32 block.right valid.2]
      exact Bool.false_ne_true
    · cases member
  · rfl

/-- `LastRecords` preserved across `TwStayRel` onto `pre ++ [extendLast inc (.entry (.received x m))]`. -/
theorem lastRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    LastRecords lwE c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [stay.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_stay r htw stay hest huna_max hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal)

/-- `RecordsInv` preserved across a single-slot `TwStayRel` update. -/
theorem recordsInv_tw_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation stay.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_stay last htw stay hest huna_max hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal

end TwStay

/-! ## TIME-WAIT tick that logs nothing (`TwPreserved`)

The arrival tick on a live TIME-WAIT row whose deadline is not reached (the calm
`Conn::tick` branch or no timer due) keeps every field the records read
(`TwPreserved`), but for the clock, which only moves forward, and the unanswered
probes, which can only drop from TIME-WAIT's zero. The log is unchanged. -/

section TwTick
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `RowRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same record. -/
theorem rowRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RowRecords lwE r1 inc := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hst : r1.state = row.state := keeps.state.trans htw.symm
  have notSynRecv : r1.state ≠ .SynReceived := by rw [keeps.state]; exact conn.State.noConfusion
  have hfh : row.retrans.first_handoff = .None :=
    (old.1.deferred_origin h4t).non_live_no_handoff (Or.inr (Or.inr htw))
  have hprobes : r1.probes_unanswered = row.probes_unanswered := by
    have zero : row.incarnation.probes_unanswered = 0#u8 := old.2.1.tw_probes_zero htw
    have bound := keeps.probes_le
    change r1.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
    change r1.incarnation.probes_unanswered = row.incarnation.probes_unanswered
    rw [zero] at bound ⊢
    apply UScalar.eq_of_val_eq
    exact Nat.eq_zero_of_le_zero bound
  exact rowRecords_of_append_finAckOwed (iwRow := fun _ => TcpLayerTopRowIwCount.IwCount.of_tw keeps.state)
    (ltRow := fun _ => TcpLayerTopRowIwCount.LtCredit.of_tw keeps.state)
    (inc' := inc) (es := [])
    (advisedKept := fun run => by
      rcases run with lt | held
      · rw [keeps.send, huna_max] at lt; exact absurd lt (Nat.lt_irrefl _)
      · rw [keeps.retrans, hfh] at held; cases held)
    (rxtEq := by rw [keeps.send_cold]) (fsaEq := by rw [keeps.send_cold]) (earlyEq := keeps.early)
    (resendEq := keeps.resend) (creditEq := by rw [keeps.send_cold]) (limitedEq := fun h => by rw [keeps.cold_limited]; exact h) (budgetEq := by rw [keeps.send_cold])
    (sentEq := by rw [keeps.send_cold]) (partialEq := by rw [keeps.send_cold])
    (isnDue := fun _ => isnDuePassive_of_tw keeps.state)
    (fastRu := fun o => fastRecoverLtRu_of_same o hst keeps.agreed keeps.congestion keeps.ecn_red)
    (synRecvIsn := fun h => absurd h notSynRecv)
    (unheld := fun _ => synRecvUnheld_of_state notSynRecv)
    (synTimers := fun _ => synTimersQuiet_of_state ⟨by rw [keeps.state]; exact conn.State.noConfusion,
      notSynRecv⟩)
    (cursor := fun _ => timeoutResendCursor_of_not_timeout (by
      rw [keeps.congestion]
      exact old.1.resent_sync.not_timeout h4t (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))))
    old hst keeps.send keeps.congestion
    keeps.retrans (SendColdKept.of_eq keeps.send_cold) keeps.agreed keeps.ends keeps.keep_alive_ms
    hprobes keeps.ecn_ece (by rw [keeps.now]; exact hle) keeps.challenge
    (fun hss => absurd hss (by rw [keeps.state]; exact conn.State.noConfusion))
    (by rw [keeps.retrans]) keeps.probe_answered rfl
    (fun _ => crossingTaken_of_not_synRecv notSynRecv)
    (fun _ => crossingAwaited_of_not_synRecv notSynRecv)
    (fun before _ => by
      rw [show r1.agreed = row.agreed from keeps.agreed, show r1.karn = row.karn from keeps.karn,
        show r1.send = row.send from keeps.send]
      exact before h4t)
    (fun est => rtoEst_of_same est (fun _ => h4t) keeps.rtt rfl)
    keeps.last_send (by rw [keeps.sacked]) rfl (List.append_nil _).symm
    (fun _ he => by simp at he) (fun _ he => by simp at he) id
    (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.reopen])
    (fun _ => finAckOwed_of_tw keeps.state) keeps.last_ack_sent
    (by simp only [TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps, keeps.send_cold,
      keeps.settings])
    (by rw [keeps.send_cold]) (by rw [keeps.send_cold])
    (fun _ => closingNoText_of_not_closing (by rw [keeps.state]; exact conn.State.noConfusion))
    (fun origin => DeferredOriginRowInv.of_timeWait keeps.state (by rw [keeps.retrans]; exact hfh)
      origin.syn_prefix_sync
      (origin.idle_probe_far.of_send (fun _ => h4t) keeps.send (by rw [keeps.retrans])
        (by rw [keeps.retrans])))
    (fun _ _ hcase _ => by
      exfalso
      rcases hcase with hlt | hd
      · rw [keeps.send, huna_max] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [keeps.retrans, hfh] at hd
        cases hd)
    (fun _ => synAckAck_of_tw keeps.state) (fun _ => seatReads_of_tw keeps.state)
    (fun _ => rtoArmed_of_una_eq_max (by rw [keeps.send]; exact huna_max))
    (fun _ => issGuard_of_tw keeps.state)
    (by rw [keeps.recv_cold]) (by rw [keeps.recv])

/-- `LastRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same records. -/
theorem lastRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {L : List (Inc Msg)} {now1 : U64}
    (old : LastRecords lwE row L)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    LastRecords lwE r1 L :=
  ⟨fun inc hlast => rowRecords_tw_preserved (old.last inc hlast) htw keeps hle huna_max,
    SavedEst.of_not_synReceived (by rw [keeps.state]; exact conn.State.noConfusion)⟩

/-- `RecordsInv` across a single-slot TIME-WAIT tick that keeps `TwPreserved`; the records
`cs` are unchanged. -/
theorem recordsInv_tw_preserved {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row r1 : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some r1))
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RecordsInv laws s' cs := by
  have hid : slotRecordId at_ r1 = slotRecordId at_ row :=
    recordId_of_generation keeps.generation
  refine recordsInv_step hold count other (fun _ _ => rfl) hslot at_row (fun last => ?_)
  rw [hid]
  exact lastRecords_tw_preserved last htw keeps hle huna_max

end TwTick

/-! ## TIME-WAIT reset (`TwResetRel`) -/

section TwReset
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TwResetRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_tw_reset
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hreset : TwResetRel row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hreset.state]; exact id)

/-- `RecordsInv` preserved across exact-seq `<RST>` in `TIME-WAIT` (`TwResetRel`, `c'.state = .Closed`). -/
theorem recordsInv_tw_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hreset : TwResetRel row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hreset.state]; exact id) cs'_other

end TwReset

/-! ## 4. TIME-WAIT reopen -> `SYN-RECEIVED` (`TcpLayerTopCloseArriveReopen`) -/

section TwReopen
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem reopen_first_handoff_and_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hrun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 := by
  obtain ⟨actual, actualRun, native⟩ :=
    reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  rw [hrun] at actualRun
  obtain rfl := TcpLayerArrive.ok_inj actualRun
  unfold arrive.Conn.reopen_from_time_wait at hrun
  obtain ⟨_, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨accepted, hAcc, hRest⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' hRest
  have firstHandoff := TcpLayerTopHandshakeConnOps.accept_syn_first_handoff_none hAcc
  unfold user.Conn.accept_syn at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  simp only [lift, bind_ok] at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  iterate 10 (obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc)
  obtain ⟨s3, hs3, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨s4, hs4, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨edge, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ s4 hs4
  obtain rfl := Result.ok_injective hAcc.symm
  have bufferEmpty : s3.recv_buffer.len = 0#usize := by
    exact congrArg ring.Ring.len native.recv_buffer
  have next := native.recv_next
  change s3.recv.next.val = _ at next
  have nextFits : s3.recv.next.val + 65535 ≤ U64.max := by
    have segFits : seg.seq.val < 2 ^ 32 := by scalar_tac
    have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    rw [U64.max_eq, next, cycle]
    omega
  obtain ⟨edge', offered, _, edgeLimit⟩ := TcpLayerTopHandshakeConnOps.offer_syn_window_spec
    iR iM eR eM lwB s3 (by rw [bufferEmpty]; exact Nat.zero_le _) nextFits
  rw [hs4] at offered
  have edgeEq : edge = edge' := congrArg (fun r : conn.Conn B E => r.recv.edge)
    (TcpLayerArrive.ok_inj offered)
  refine ⟨firstHandoff, ?_⟩
  change edge.val - s3.recv.next.val ≤ 65535
  rw [edgeEq]
  omega

/-- A reopened SYN-RECEIVED row starts without a deferred first handoff. -/
theorem reopen_from_time_wait_first_handoff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).1

/-- The reopened SYN-RECEIVED row offers the unscaled SYN window. -/
theorem reopen_from_time_wait_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).2

/-- **Exercises `LastRecords.saved` / `savedEst_of_reopen_extendLast`**: the TIME-WAIT RTT
estimator saved into `c'.reopen.saved` on `reopen_from_time_wait` contains the spec's
estimate at the end of the closed TIME-WAIT incarnation
(`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`). -/
theorem savedEst_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg} {x_reop : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1) :
    SavedEst c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) := by
  refine savedEst_of_reopen_extendLast old.1.rto_est_sync (four_of_timeWait htw) ?_ ?_
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    exact pres.rtt
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    have saved := savedTwRecords_of_reopen (e := .entry (.received x_reop m)) old htw hunaMax hnow
    exact
      { probes_zero := by
          apply UScalar.eq_of_val_eq
          have bound := pres.probes_le
          change live.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
          rw [saved.probes_zero] at bound
          exact Nat.eq_zero_of_le_zero bound
        no_handoff := by change live.retrans.first_handoff = _; rw [pres.retrans]; exact saved.no_handoff
        deferred_none := saved.deferred_none
        ecn_off_quiet := by
          change live.agreed.ecn = .Off → live.ecn.ece_owed = false
          rw [pres.agreed, pres.ecn_ece]; exact saved.ecn_off_quiet
        ecn_may_mark := by change live.agreed.ecn = .On → _; rw [pres.agreed]; exact saved.ecn_may_mark
        challenge_window := by
          change live.challenge.window_ms.val ≤ c'.now.val
          rw [pres.challenge, facts.now_eq]; exact saved.challenge_window
        challenge_count := by
          intro rb key
          rw [show live.incarnation.challenge = row.incarnation.challenge from pres.challenge]
          exact saved.challenge_count rb key
        probe_seen := by change (live.retrans.probe_seen = true ↔ _); rw [pres.retrans]; exact saved.probe_seen
        probe_answered := by
          change live.probe_answered = .Yes → live.retrans.probe_seen = true
          rw [pres.probe_answered, pres.retrans]; exact saved.probe_answered
        newreno_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.newreno_sync
        limited_sync := by change _ → _ → _ → _ ≤ live.send_cold.limited_sent.val; rw [pres.send_cold]; exact saved.limited_sync
        rto_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.rto_sync
        last_send_sync := by rw [hls]; exact saved.last_send_sync
        syn_prefix := saved.syn_prefix
        shift_off := by
          change live.agreed.scaling = .Off → live.agreed.send_shift.val = 0
          rw [pres.agreed]; exact saved.shift_off
        resent := by
          rw [show live.incarnation.send_cold = row.incarnation.send_cold from pres.send_cold,
            show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.resent
        sack_nil := saved.sack_nil
        r1_advice := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.r1_advice
        r1_report := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.r1_report
        idle_probe_far := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.retrans = row.incarnation.retrans from pres.retrans]
          exact saved.idle_probe_far
        fin_past_iss := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.fin_past_iss
        fast_una_le := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.fast_una_le
        cwnd_le_largest := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.cwnd_le_largest
        cwnd_floor := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.retrans = row.incarnation.retrans from pres.retrans]
          exact saved.cwnd_floor
        mss_pos := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.mss_pos
        fast_recover_lt_ru := by
          rw [show live.incarnation.agreed = row.incarnation.agreed from pres.agreed,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until
              from pres.ecn_red]
          exact saved.fast_recover_lt_ru
        dup_zero := saved.dup_zero,
        karn_unsampled := by
          rw [show live.incarnation.agreed = row.incarnation.agreed from pres.agreed,
            show live.incarnation.karn = row.incarnation.karn from pres.karn,
            show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.karn_unsampled
        fast_gate := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.agreed = row.incarnation.agreed from pres.agreed]
          refine ⟨saved.fast_gate.1, saved.fast_gate.2.1, fun c h0 => saved.fast_gate.2.2
            (by rw [← show live.incarnation.send_cold = row.incarnation.send_cold from pres.send_cold]
                exact c)
            (pres.cold_limited.symm.trans h0)⟩ }

/-- Protocol projection of `reopenCarried old y_syn m` with `own = []` is `[.received y_syn]`. -/
theorem reopen_cNew_proto (old : List (Ev Msg)) (y_syn : Rx) (m : RecvMore)
    (cNew : Inc Msg)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] ∧
    cNew.proto = [.received y_syn] := by
  have hent : entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] := by
    change entries (cNew.carried ++ cNew.own) = _
    rw [hown, List.append_nil, hc, TcpLayerTopCloseArriveReopenRfc.reopenCarried_entries]
  refine ⟨hent, ?_⟩
  change proj (entries cNew.log) = [.received y_syn]
  rw [hent, proj_snoc_received]
  have hpre : proj ((entries old).filter Entry.setting) = [] := by
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  rw [hpre, List.nil_append]

/-- `RowSackCong` for the reopened `SYN-RECEIVED` row: `c'.sacked.len = 0`, and the
new log (the carried settings, then the SYN) has an empty SACK history (it has sent
no SYN, so SACK is not agreed on it). -/
theorem rowSackCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowSackCong lwE c' cNew := by
  refine RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by rw [facts.send_max, facts.send_una]))) (by rw [facts.sacked]; rfl) (fun _ => ?_)
  apply TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed
  rw [(reopen_cNew_proto old y_syn m cNew hc hown).1, TcpProtoSpec.SendStream.proj_append,
    show proj ((entries old).filter Entry.setting) = [] by
      rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
      exact settingsCarried_proj old,
    List.nil_append]
  rfl

/-- Unconditional `RowPathCong` for the reopened `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowPathCong c' cNew := by
  have hfar : c'.send_cold.path_mss = seq.FAR := by
    rw [facts.send_cold]; simp [conn.SendCold.EMPTY]
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  exact RowPathCong.fresh hfar (fun cfg => by
    rw [hproto]
    simpa using pathLimit_append_quiet cfg [] [.received y_syn]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- Unconditional `RowRecovery` for the reopened `SYN-RECEIVED` row (`RowRecovery.of_presyn`). -/
theorem rowRecovery_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowRecovery c' cNew := by
  obtain ⟨hent, hproto⟩ := reopen_cNew_proto old y_syn m cNew hc hown
  let tr0 := (entries old).filter Entry.setting
  have hquiet0 : ∀ e ∈ tr0, Quiet e := by
    intro e he
    have hs := (List.mem_filter.mp he).2
    cases e with
    | user _ call =>
      cases call <;> simp [Entry.setting, UserCall.isSetting] at hs
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [Entry.setting] at hs
  have hlim0 : limitedSent cNew.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent cNew.agreed)
      (limitedSent_snoc_reaction cNew.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hpre_proj : proj tr0 = [] := by
    change proj ((entries old).filter Entry.setting) = []
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  have huna_rx : (sndState cNew.agreed (proj tr0 ++ [.received y_syn])).una =
      (sndState cNew.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hlim : limitedSent cNew.agreed (entries cNew.log) = 0 := by
    rw [hent, limitedSent_snoc_received_old cNew.agreed tr0 y_syn m
      (acksNew_false_of_una_eq cNew.agreed _ y_syn huna_rx), hlim0]
  have hdef0 : deferredRtoOrigin cNew.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin cNew.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact deferredRtoOrigin_snoc_quiet cNew.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hdef : deferredRtoOrigin cNew.agreed (entries cNew.log) = none := by
    rw [hent]
    exact deferredRtoOrigin_snoc_received_none cNew.agreed tr0 y_syn m
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : RtoEst c' cNew := by
    intro _
    have hc_none : (RttProofs.tcp c'.rtt).estimate = none := by
      rw [facts.rtt]; rfl
    have hl_none : (rtoAfter tcpEndpointConfig.rto cNew.agreed (entries cNew.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto cNew.agreed [] (entries cNew.log)
        (fun e he => by
          rw [hent, List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hs := (List.mem_filter.mp hset).2
            cases e with
            | rtt _ _ => simp [Entry.setting] at hs
            | rttCleared _ => simp [Entry.setting] at hs
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ
      exact happ
    rw [hc_none, hl_none]
    trivial
  have hlastSend : LastSendLe c' cNew :=
    lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs cNew.proto).filter _).getLast?.map _ = none
      rw [hproto]; rfl)
  exact RowRecovery.of_presyn
    (by rw [facts.send_max, facts.send_iss])
    hlim
    (by rw [facts.send_max, facts.send_una])
    hhandoff
    hdef
    (by rw [hproto]; exact Nat.zero_le 1)
    (karnUnsampled_of_no_sends (by
      rw [hent]
      intro e he z m' h'
      rcases List.mem_append.mp he with h | h
      · exact (hquiet0 e h).not_sent z m' h'
      · simp only [List.mem_singleton] at h
        subst h
        cases h'))
    hrtoEst
    hlastSend
    (DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by simp [facts.timers, conn.Timers.NONE]))
      (by
        intro pre hpre
        rw [hent] at hpre
        rcases prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := append_quiet_of_snoc (deferredRtoOrigin cNew.agreed)
            (deferredRtoOrigin_snoc_quiet cNew.agreed) [] pre
            (fun e he => hquiet0 e (by
              change e ∈ (entries old).filter Entry.setting
              rw [← hsuf]
              exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · rw [← hent]; exact hdef)
      (IdleProbeFar.of_far facts.probe_since))
    (UnaSinceFar.of_disarmed (by simp [facts.timers, conn.Timers.NONE]))
    (ResentSync.of_fresh (by rw [facts.send_max, facts.send_una])
      (by simp [facts.send_cold, conn.SendCold.EMPTY])
      (by rw [hent]; exact timerResentPosition_bit_quiet_received _ _ _ _ hquiet0 _)
      (by rw [facts.cong_recovery]; exact fun h0 => nomatch h0))
    (TcpLayerTopRowRecovery.dupIdle_of_zero (by
      have hdup0 : dupAcks cNew.agreed tr0 = 0 := by
        have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks cNew.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction cNew.agreed) [] tr0
          (fun e he => Or.inl (hquiet0 e he))
        rw [List.nil_append] at h
        rw [h]; rfl
      rw [hent, TcpProtoSpec.dupAcks_snoc_received cNew.agreed tr0 y_syn m,
        acksNew_false_of_una_eq cNew.agreed _ y_syn huna_rx,
        isDuplicateAck_false_of_idle cNew.agreed _ y_syn (by rw [hpre_proj]; rfl), hdup0]
      rfl))
    (TcpLayerTopRowRecovery.FastGate.of_not_fast
      (fun _ hne => (hne (by rw [facts.send_next, facts.send_max])).elim)
      (fun _ _ ho => facts.sack_repair ho)
      (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by simp [facts.send_cold, conn.SendCold.EMPTY]))
      (by rw [facts.cong_recovery]; exact fun h0 => nomatch h0))
    (by
      intro _ _ _ fast
      rw [facts.cong_recovery] at fast
      cases fast)
    (by
      have noIss := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil cNew.agreed cNew.proto
        (by rw [hproto]; rfl)
      unfold earliestOutstanding
      simp [noIss])
    (by rw [hproto]; simp [established, sndState, withPrefix, withPrefixAux, SndState.init]; intro _; simp [sndStep])

/-- The setting calls a reopen carries record no reduction. -/
private theorem noRed_entries_settingsCarried :
    ∀ (l : List (Ev Msg)) (x : Entry Msg), x ∈ entries (settingsCarried l) →
      TcpLayerTopRowReads.NoRedEntry x
  | [], x, hx => by simp [settingsCarried, entries] at hx
  | e :: l, x, hx => by
    unfold settingsCarried at hx
    rw [List.filter_cons] at hx
    split at hx
    · rename_i hs
      cases e with
      | entry en =>
        simp only [entries, List.mem_cons] at hx
        rcases hx with rfl | hx
        · cases x <;> simp_all [Ev.setting, Entry.setting, TcpLayerTopRowReads.NoRedEntry]
        · exact noRed_entries_settingsCarried l x hx
      | _ => simp [Ev.setting] at hs
    · exact noRed_entries_settingsCarried l x hx

/-- Read the reopened SYN-RECEIVED row with its native unscaled SYN window. It has not
sent its SYN,ACK (SND.MAX = ISS), so `ecn_may_mark` does not apply yet. -/
theorem rowReads_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64) :
    RowReads c' cNew := by
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  have noInitial : (ourSyns cNew.proto).any (·.isInitialSyn) = false := by
    rw [hproto]; simp [ourSyns, txs, Event.tx?]
  have notAwaited : c'.incarnation.send_cold.crossing ≠ .Awaited := by
    change c'.send_cold.crossing ≠ .Awaited
    rw [facts.send_cold]
    simp [conn.SendCold.EMPTY]
  obtain ⟨wnd, marker⟩ := unsent_of_fields window notAwaited
  -- The reopened row is in SYN-RECEIVED.
  refine RowReads.of_states [.SynReceived] (state_mem_single facts.state) ?_
  states_rest
  case first_syn_ack =>
    exact firstSynAck_of_gone_unsent (by rw [facts.send_cold]; simp [conn.SendCold.EMPTY])
      (Or.inr (facts.send_max.trans facts.send_iss.symm))
  case fin_past_iss =>
    exact finPastIss_of_not_sent (fun at' h => by rw [facts.send_fin] at h; cases h)
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_not_fast (by rw [facts.cong_recovery]; intro h; cases h)
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [facts.cong_recovery]; intro h; cases h)
  case fast_una_le =>
    exact fastUnaLe_of_not_fast (by rw [facts.cong_recovery]; intro h; cases h)
  case iss_guard =>
    -- the reopened row holds no hold and opens with the initial window of its send MSS
    refine issGuard_of_iw (by rw [facts.ecn]; simp [conn.EcnState.OFF]) ?_ ?_
    · rw [facts.cong_mss]
      exact Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
    · rw [facts.cong_cwnd, facts.cong_mss]
      unfold initialWindow initialWindowSegments
      split_ifs <;> omega
  case mss_pos =>
    -- the reopen kept a usable (nonzero) send MSS, the congestion MSS
    intro _
    rw [facts.cong_mss]
    exact Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
  case cwnd_le_largest =>
    intro _
    have hm := facts.cg_wf.1
    rw [facts.cong_mss] at hm
    refine ⟨?_, by rw [facts.cong_ssthresh]⟩
    rw [facts.cong_cwnd]
    split_ifs <;> omega
  case cwnd_floor =>
    -- the reopened row opens with ssthresh at the largest window and cwnd at the initial window
    intro _
    have hm := facts.cg_wf.1
    rw [facts.cong_mss] at hm
    refine ⟨by rw [facts.cong_ssthresh, facts.cong_mss]; omega, fun _ => ?_,
      Or.inl facts.probe_at⟩
    rw [facts.cong_cwnd, facts.cong_mss]
    split_ifs <;> omega
  case ka_off_probes =>
    exact kaOffProbes_of_zero facts.probes_unanswered
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_clear (by rw [facts.ecn]; simp [conn.EcnState.OFF])
  case ecn_may_mark =>
    exact fun _ _ ready _ => absurd (ready facts.state)
      (by rw [facts.send_iss, facts.send_max]; exact Nat.lt_irrefl _)
  case challenge_sync =>
    exact challengeSync_of_zero
      (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT])
      (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT])
  case probe_sync =>
    exact fun _ => by
      rw [facts.probe_seen, facts.probe_answered, hproto]
      exact ⟨by simp [withPrefix, withPrefixAux], fun h => by cases h⟩
  case crossing_taken =>
    exact crossingTaken_of_no_initialSyn noInitial
  case crossing_awaited =>
    exact crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact wnd
  case unsent_crossing =>
    exact marker
  case awaited_syns =>
    exact awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact finAckOwed_of_far (by rw [facts.timers]; simp [conn.Timers.NONE])
  case awaited_fresh =>
    exact awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact synRecvMaxLe_of_le (by rw [facts.send_max, facts.send_iss]; omega)
  case awaited_open =>
    exact awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact awaitedQuiet_of_not_awaited notAwaited
  case syn_unseen =>
    exact synUnseen_of_probe_false facts.probe_seen
  case synack_head =>
    exact synackHead_of_head (by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
      rw [hproto]
      exact TcpLayerTopRowSynUnacked.head_single_received _ _)
  case shift_off =>
    exact fun _ _ => by
      rw [facts.agreed_send_shift, facts.agreed_scaling]
      cases decoded.options.window_scale <;> simp
  case synack_ack =>
    exact synAckAck_of_max (facts.send_max.trans facts.send_iss.symm)
  case isn_due_passive =>
    exact isnDuePassive_of_reopened (by rw [facts.reopen])
  case syn_recv_unheld =>
    exact synRecvUnheld_of_clear (by rw [facts.ecn]; simp [conn.EcnState.OFF])
  case syn_timers_quiet =>
    exact synTimersQuiet_of_vals (by rw [facts.timers]; simp [conn.Timers.NONE])
      (by rw [facts.timers]; simp [conn.Timers.NONE])
      facts.probes_unanswered
  case seat_reads =>
    exact seatReads_of_zero (by rw [facts.ecn]; simp [conn.EcnState.OFF]) hhandoff
      (by rw [facts.ecn]; simp [conn.EcnState.OFF]) (by
        -- the reopen carries setting calls and the SYN: no reduction (`reopenCarried`)
        have hent : entries cNew.log = entries (settingsCarried old) ++ [.received y_syn m] := by
          show entries (cNew.carried ++ cNew.own) = _
          rw [hc, hown, List.append_nil, reopenCarried, HostCalls.Uniq.entries_append]
          all_goals rfl
        rw [hent]
        refine TcpLayerTopRowReads.lastReductionOffset_append_noRed _ _ _ ?_
          (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
        have h0 := TcpLayerTopRowReads.lastReductionOffset_append_noRed cNew.agreed []
          (entries (settingsCarried old)) rfl (noRed_entries_settingsCarried old)
        rw [List.nil_append] at h0
        exact h0) (by
        rw [facts.cong_cwnd, facts.cong_mss]
        have hp := Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
        split_ifs <;> omega)
  case syn_recv_fresh =>
    exact synRecvFresh_of_cong
      { mss_eq := facts.cong_mss
        not_fast := by rw [facts.cong_recovery]; intro h; cases h
        prev_loss_zero := by rw [facts.send_cold]; simp [conn.SendCold.EMPTY]
        iw_cap := by
          rw [facts.cong_cwnd, facts.cong_mss]
          unfold initialWindow initialWindowSegments
          split_ifs <;> omega
        early_far := by rw [facts.recv_cold]; simp [conn.RecvCold.EMPTY]
        recover_unsent := fun _ _ => facts.cong_recover }
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [facts.send_una, facts.send_max])
  case syn_recv_lost =>
    exact synRecvLost_of_fresh (by rw [hproto]; rfl)
      (by rw [hproto]; exact synLost_single _) 

/-- `RowRecords` for the reopened `SYN-RECEIVED` row. -/
theorem rowRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64) :
    RowRecords lwE c' cNew :=
  ⟨rowRecovery_tw_reopen facts hhandoff hc hown,
   rowReads_tw_reopen facts hhandoff window hc hown usable,
   rowPathCong_tw_reopen facts hc hown,
   rowSackCong_tw_reopen facts hc hown⟩

/-- `LastRecords` for the reopened `SYN-RECEIVED` row against
`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`, combining `rowRecords_tw_reopen`
and `savedEst_tw_reopen`. -/
theorem lastRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64) :
    LastRecords lwE c'
      (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) where
  last := fun inc' hlast => by
    have hlast_eq : (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)),
        cNew]).getLast? = some cNew := by simp
    rw [hlast_eq] at hlast
    obtain rfl := Option.some.inj hlast.symm
    exact rowRecords_tw_reopen facts hhandoff window hc hown usable
  saved := savedEst_tw_reopen (old.last inc (by simp)) htw hunaMax hnow hls pres facts

/-- `RecordsInv` preserved across `TIME-WAIT` reopen -> `SYN-RECEIVED` (`csReopen`). -/
theorem recordsInv_tw_reopen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts (bufLaw laws) live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation (facts.generation.trans pres.generation)
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_reopen last htw hunaMax hnow hls pres facts hhandoff window hc hown usable

end TwReopen

end TcpLayerTopRowsInvPlusClose
