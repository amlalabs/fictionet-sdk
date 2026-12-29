import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

import TcpLayer.Top.Join.WaitersHeld

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCommon

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 3 (close): shared arrival bridge lemmas (`TcpLayerTopCloseArriveCommon`)

Reusable across all Phase 3 live-row arrival cases (`Reopen`, `TimeWait`,
`Closing`/`LastAck`, `OpenFin`):
* `checksumOk_netSwap` & `received_netSwap`: `TcpProtoSpec.checksumOk` and
  `Received` are invariant under swapping local/remote addresses (`netSwap`).
* `decode_received_ok_spec_facts`: lifts the runtime receive decoder result
  through the checked option summary to a `TcpProtoSpec.Segment` `segSpec`
  with `Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec)`,
  `hdrOf decoded.fields = segSpec.header`, `Rep decoded.options segSpec.options`,
  and exact `arrive.Seg` field equalities.
* `below_transport_exact`: exact `SegmentIn` formula for
  `tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))`,
  matching `ce_of_spec` and `TcpLayerHost.syn_ignored_rfc`.
* `ends_of_eq_row_ends` & `network_of_row_pair`: connects incoming `net` and
  ports to `row.ends` and `network inc.pair = some (netSwap (TcpSegmentRfc.netOf net))`.
* `timeWait_send_clean`: on any `TimeWait` row under `TcpTopRel`,
  `row.send.una = row.send.max`, `row.send.next = row.send.una`,
  `row.send_buffer.len = 0#usize`, `row.keep_alive_at = seq.FAR`,
  `row.timers.idle = row.user_timeout_at`, `row.recv.fin = true`, and
  `le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true`.
* `tick_timeWait_live_spec`, `heard_timeWait_live_spec`, and
  `tick_row_for_take_timeWait_live_spec`: execute `output.Conn.tick`,
  `alive.Conn.heard`, and `Tcp.tick_row_for_take` on any live `TimeWait` row
  (`isTimeWaitDue = false`, `user_timeout_at` not due).
-/

variable {M Bf Rn Rw Ow : Type}

/-- A TIME-WAIT arrival consumed by the native host, with its event batch. -/
def TimeWaitTaken (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ final es, Tcp.arrive_ready mem s now b = ok (.Done, final) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below b]) ∧
    form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now)

theorem TimeWaitTaken.toArriveObl {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨final, es, run, related, atTime, onTime⟩ := taken
  exact ⟨.Done, final, run, trivial,
    Or.inl ⟨es, related, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- A TIME-WAIT arrival consumed by the native host, with its event batch and the
records step from the witness `cs` it was proved at. -/
def TimeWaitTakenRecords (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ final es, Tcp.arrive_ready mem s now b = ok (.Done, final) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below b]) ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs final (l ++ es) ∧
    form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now) ∧
    TcpLayerTopJoin.RetiresWaits mem s final es

theorem TimeWaitTakenRecords.toTaken {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨final, es, run, related, _, atTime, onTime, _⟩ := taken
  exact ⟨final, es, run, related, atTime, onTime⟩

theorem TimeWaitTakenRecords.toArriveOblRecords
    {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  obtain ⟨final, es, run, related, step, atTime, onTime, _⟩ := taken
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done run related step atTime onTime

/-- Pure `EndpointTraceUntimed` helper: when `sendStream tr = []` (`written tr = 0`),
`ended (proj tr) = false`, and `ourFinAcked a (proj tr) = true`, `(sndState a (proj tr)).una ≠ iss0`. -/
private theorem ourFinAcked_una_ne_iss_of_written_zero {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handedOff cookie)
    (hne : ended (proj tr) = false)
    (hwr0 : written tr = 0)
    (hofa : ourFinAcked a (proj tr) = true)
    {iss0 : UInt32} (hiss : (sndState a (proj tr)).iss = some iss0) :
    (sndState a (proj tr)).una ≠ iss0 := by
  have hShape := het.1
  have hValid := het.valid_trace
  have hSendData := het.send_data
  have hEvs := hValid.2.2.2.2.2.2.2.2.2.2
  have hstream_nil : sendStream tr = [] := List.eq_nil_of_length_eq_zero hwr0
  -- Every `streamSend` in `tr` has `newOctets = 0` (so `data = []` on every new send).
  -- More directly: by induction on `n ≤ tr.length`, before our FIN,
  -- `(sndState a (proj (tr.take n))).iss = some i → nxt = i + 1`!
  have hno_new_data : ∀ k x m, tr[k]? = some (.sent x m) →
      streamSend a (proj (tr.take k)) x.seg = true →
      ∀ j < x.seg.data.length, sentBefore a (proj (tr.take k)) (x.seg.firstDataSeq + UInt32.ofNat j) = true := by
    intro k x m hk hss j hj
    cases hsb : sentBefore a (proj (tr.take k)) (x.seg.firstDataSeq + UInt32.ofNat j) with
    | true => rfl
    | false =>
      exfalso
      have hpe := prefixes_take_snoc tr k (.sent x m) hk
      have hsd := hSendData (tr.take k, .sent x m) hpe hss j hj hsb
      have hsub_nil : sendStream (tr.take k) = [] := by
        have hlen : (sendStream (tr.take k)).length ≤ (sendStream tr).length := by
          conv_rhs => rw [← List.take_append_drop k tr]
          unfold sendStream; rw [List.filterMap_append, List.flatten_append, List.length_append]; omega
        rw [hstream_nil] at hlen; exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [hsub_nil] at hsd; simp at hsd
  -- Induct on prefixes of `tr` while `ourFinSeq = none`:
  -- `sndState` has `iss = none → una = 0 ∧ nxt = 0`, `iss = some i → nxt = i + 1`,
  -- and every `sentBefore` byte is `false` (no data bytes ever sent!).
  have hinv_pre : ∀ n ≤ tr.length, ourFinSeq (proj (tr.take n)) = none →
      (∀ i, (sndState a (proj (tr.take n))).iss = some i →
        (sndState a (proj (tr.take n))).nxt = i + 1) ∧
      (∀ y, sentBefore a (proj (tr.take n)) y = false) := by
    intro n
    induction n with
    | zero =>
      intro _ _
      exact ⟨fun _ h => by simp [proj, sndState, withPrefix, withPrefixAux, SndState.init] at h,
        fun _ => by simp [proj, sentBefore, sentOctets, withPrefix, withPrefixAux]⟩
    | succ n ih =>
      intro hn hnof
      have hlt : n < tr.length := by omega
      obtain ⟨e, he⟩ : ∃ e, tr[n]? = some e := ⟨tr[n]'hlt, List.getElem?_eq_getElem hlt⟩
      have htk : tr.take (n + 1) = tr.take n ++ [e] := by
        rw [List.take_add_one, he, Option.toList_some]
      have hproj_tk : proj (tr.take (n + 1)) = proj (tr.take n) ++ (match e.event? with | some ev => [ev] | none => []) := by
        rw [htk]; unfold proj; rw [List.filterMap_append]; cases h0 : e.event? <;> simp [h0]
      have hnof_prev : ourFinSeq (proj (tr.take n)) = none := by
        rw [hproj_tk] at hnof
        unfold ourFinSeq txs at hnof ⊢
        rw [List.filterMap_append, List.find?_append] at hnof
        rw [Option.map_eq_none_iff] at hnof ⊢
        cases h0 : (List.filterMap Event.tx? (proj (tr.take n))).find? _ with
        | none => rfl
        | some _ => simp [h0] at hnof
      obtain ⟨ih_nxt, ih_sb⟩ := ih (by omega) hnof_prev
      cases e with
      | sent tx m =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.sent tx] := by
          simpa [Entry.event?] using hproj_tk
        have hmem_p : (proj (tr.take n), Event.sent tx) ∈ withPrefix (proj tr) := by
          have hsp : proj tr = proj (tr.take n) ++ [.sent tx] ++ proj (tr.drop (n + 1)) := by
            conv_lhs => rw [← List.take_append_drop n tr]
            have hdrop : tr.drop n = Entry.sent tx m :: tr.drop (n + 1) := by
              have hget : tr[n]'hlt = Entry.sent tx m := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans he)
              rw [← hget]; exact List.drop_eq_getElem_cons hlt
            rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
          rw [hsp]
          have hget : (proj (tr.take n) ++ [.sent tx] ++ proj (tr.drop (n + 1)))[(proj (tr.take n)).length]? =
              some (.sent tx) := by simp
          simpa [List.take_append_of_le_length (le_refl _)] using
            withPrefix_take_snoc_ev _ (proj (tr.take n)).length (.sent tx) hget
        have hevOk := hEvs _ hmem_p
        have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
        have hfin_f : tx.seg.header.flags.fin = false ∨ tx.seg.header.flags.rst = true := by
          by_cases hr : tx.seg.header.flags.rst = true
          · exact Or.inr hr
          · left
            have hrf : tx.seg.header.flags.rst = false := by cases h0 : tx.seg.header.flags.rst <;> simp_all
            cases hf : tx.seg.header.flags.fin with
            | false => rfl
            | true =>
              rw [hproj1] at hnof
              unfold ourFinSeq txs at hnof
              rw [List.filterMap_append, List.find?_append] at hnof
              simp [Event.tx?, hf, hrf] at hnof
        -- Show `tx.seg.data = []` whenever `streamSend = true`
        have hdata_nil : streamSend a (proj (tr.take n)) tx.seg = true → tx.seg.data = [] := by
          intro hss
          cases hdl : tx.seg.data with
          | nil => rfl
          | cons b rest =>
            exfalso
            have h0 := hno_new_data n tx m he hss 0 (by rw [hdl]; simp)
            rw [ih_sb] at h0; cases h0
        -- Show `tx` cannot advance `nxt` past `iss + 1` and adds no `sentOctets`
        rw [hproj1]
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.sent tx]) y = false := by
          intro y
          by_cases hss : streamSend a (proj (tr.take n)) tx.seg = true
          · rw [sentBefore_snoc_sent_nil a (proj (tr.take n)) tx (hdata_nil hss) y]; exact ih_sb y
          · have hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = true := by
              unfold streamSend at hss
              cases hr : tx.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState a (proj (tr.take n))) tx.seg <;>
                simp [hr, hk] at hss ⊢
            rw [sentBefore_snoc_sent_skip a (proj (tr.take n)) tx hskip y]; exact ih_sb y
        refine ⟨?_, hsb'⟩
        intro i hi
        rw [sndState_snoc_eq] at hi ⊢
        unfold sndStep at hi ⊢
        dsimp only at hi ⊢
        by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = true
        · simp only [hskip, ↓reduceIte] at hi ⊢
          exact ih_nxt i hi
        · have hskip_f : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = false := by
            cases h0 : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) <;> simp_all
          simp only [hskip_f, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          have hrf : tx.seg.header.flags.rst = false := (Bool.or_eq_false_iff.mp hskip_f).1
          have hkf : keepAliveForm (sndState a (proj (tr.take n))) tx.seg = false := (Bool.or_eq_false_iff.mp hskip_f).2
          have hss : streamSend a (proj (tr.take n)) tx.seg = true := by
            unfold streamSend; simp [hrf, hkf]
          have hdn := hdata_nil hss
          have hff : tx.seg.header.flags.fin = false := by
            rcases hfin_f with hf | hr; exact hf; rw [hr] at hrf; cases hrf
          cases hiss0 : (sndState a (proj (tr.take n))).iss with
          | none =>
            rw [hiss0] at hi
            dsimp only at hi ⊢
            by_cases hsyn : tx.seg.isSyn = true
            · simp only [hsyn, ↓reduceIte] at hi ⊢
              obtain rfl := Option.some.inj hi
              have hlen1 : tx.seg.segLen = 1 := by
                unfold Segment.segLen; simp [hdn, hff]; unfold Segment.isSyn at hsyn; simp [hsyn]
              rw [hlen1]; rfl
            · simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at hi; rw [hiss0] at hi; cases hi
          | some i0 =>
            rw [hiss0] at hi
            dsimp only at hi ⊢
            obtain rfl := Option.some.inj hi
            have hnxt0 := ih_nxt i0 hiss0
            rw [hnxt0]
            by_cases hsyn : tx.seg.header.flags.syn = true
            · have hseq_eq : tx.seg.header.seq = i0 :=
                hevOk.2.2.2.2.2.2.2.1.2.2.2.1 hsyn i0 hiss0
              have hlen1 : tx.seg.segLen = 1 := by
                unfold Segment.segLen; simp [hdn, hff, hsyn]
              rw [hseq_eq, hlen1]
              have hltf : lt32 (i0 + 1) (i0 + UInt32.ofNat 1) = false :=
                le32_not_lt32_local (by unfold le32; simp)
              simp [hltf]
            · have hsynf : tx.seg.header.flags.syn = false := by
                cases h0 : tx.seg.header.flags.syn <;> simp_all
              have hlen0 : tx.seg.segLen = 0 := by
                unfold Segment.segLen; simp [hdn, hff, hsynf]
              have hle : le32 tx.seg.header.seq (i0 + 1) = true := by
                have := (hevOk.sent_rules.synchronized_form hsynf hrf).seq_le_next
                rwa [hnxt0] at this
              rw [hlen0]
              have hltf : lt32 (i0 + 1) (tx.seg.header.seq + UInt32.ofNat 0) = false :=
                le32_not_lt32_local (by simpa using hle)
              simp only [hltf, Bool.false_eq_true, ↓reduceIte]
      | received rx m =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.received rx] := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.received rx]) y = false :=
          sentBefore_snoc_received_false a (proj (tr.take n)) rx ih_sb
        refine ⟨?_, hsb'⟩
        intro i hi
        rw [sndState_snoc_eq] at hi ⊢
        unfold sndStep at hi ⊢
        dsimp only at hi ⊢
        split
        · rename_i h1; simp only [h1, ↓reduceIte] at hi; exact ih_nxt i hi
        · rename_i h1; simp only [h1, ↓reduceIte] at hi
          split
          · rename_i h2; simp only [h2, ↓reduceIte] at hi; exact ih_nxt i hi
          · rename_i h2; simp only [h2, ↓reduceIte] at hi; exact ih_nxt i hi
      | wire w =>
        have hw_nsent : ∀ tx, w ≠ .sent tx := fun tx hw => by
          subst hw; exact hShape _ (List.mem_of_getElem? he)
        have hw_nrecv : ∀ rx, w ≠ .received rx := fun rx hw => by
          subst hw; exact hShape _ (List.mem_of_getElem? he)
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [w] := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]
        have hsnd_eq : sndState a (proj (tr.take n) ++ [w]) = sndState a (proj (tr.take n)) := by
          rw [sndState_snoc_eq]
          cases w with
          | sent tx => exact False.elim (hw_nsent tx rfl)
          | received rx => exact False.elim (hw_nrecv rx rfl)
          | _ => rfl
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [w]) y = false := fun y =>
          (sentBefore_snoc_other a (proj (tr.take n)) w hw_nsent hw_nrecv y).trans (ih_sb y)
        rw [hsnd_eq]; exact ⟨ih_nxt, hsb'⟩
      | user t uc =>
        cases uc with
        | close =>
          have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.closeRequested t] := by
            simpa [Entry.event?] using hproj_tk
          rw [hproj1]
          have hsnd_eq : sndState a (proj (tr.take n) ++ [.closeRequested t]) = sndState a (proj (tr.take n)) := by
            rw [sndState_snoc_eq]; rfl
          have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.closeRequested t]) y = false := fun y =>
            (sentBefore_snoc_other a (proj (tr.take n)) (.closeRequested t) (fun _ h => by cases h) (fun _ h => by cases h) y).trans (ih_sb y)
          rw [hsnd_eq]; exact ⟨ih_nxt, hsb'⟩
        | _ =>
          have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) := by
            simpa [Entry.event?] using hproj_tk
          rw [hproj1]; exact ⟨ih_nxt, ih_sb⟩
      | _ =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]; exact ⟨ih_nxt, ih_sb⟩
  -- Now locate the FIRST FIN entry in `tr`!
  intro huna_eq
  unfold ourFinAcked at hofa
  cases hof : ourFinSeq (proj tr) with
  | none => rw [hof] at hofa; cases hofa
  | some fs =>
    rw [hof, huna_eq] at hofa
    have hex0 : ∃ (k : Nat), ∃ (tx : Tx) (m : SendMore), tr[k]? = some (Entry.sent tx m) ∧
        tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
      unfold ourFinSeq at hof
      obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
      have hmem_tx := List.mem_of_find?_eq_some hfind
      have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
        have h0 := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
      obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
      cases ev with
      | sent tx0 =>
        simp [Event.tx?] at heq; subst heq
        obtain ⟨en, hen, hpr_en⟩ := List.mem_filterMap.mp hev
        cases en with
        | sent tx1 m1 =>
          simp [Entry.event?] at hpr_en; subst hpr_en
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hen
          exact ⟨k, tx1, m1, hk, hpr.1, hpr.2⟩
        | wire w => simp [Entry.event?] at hpr_en; subst hpr_en; exact False.elim (hShape _ hen)
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr_en
        | _ => simp [Entry.event?] at hpr_en
      | _ => simp [Event.tx?] at heq
    classical
    let k := Nat.find hex0
    obtain ⟨tx1, m1, hk1, hf1, hr1⟩ := Nat.find_spec hex0
    have hk_lt : k < tr.length := (List.getElem?_eq_some_iff.mp hk1).1
    have hnone_k : ourFinSeq (proj (tr.take k)) = none := by
      unfold ourFinSeq
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro tx2 htx2
      obtain ⟨ev2, hev2, heq2⟩ := List.mem_filterMap.mp htx2
      cases ev2 with
      | sent tx3 =>
        simp [Event.tx?] at heq2; subst heq2
        obtain ⟨en2, hen2, hpr2⟩ := List.mem_filterMap.mp hev2
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hen2
        have hj_lt : j < k := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
        rw [List.getElem?_take_of_lt hj_lt] at hj
        cases en2 with
        | sent tx4 m4 =>
          simp [Entry.event?] at hpr2; subst hpr2
          cases hf4 : tx4.seg.header.flags.fin
          · simp [hf4]
          · cases hr4 : tx4.seg.header.flags.rst
            · exact False.elim (Nat.find_min hex0 hj_lt ⟨tx4, m4, hj, hf4, hr4⟩)
            · simp [hr4]
        | wire w =>
          simp [Entry.event?] at hpr2; subst hpr2
          exact False.elim (hShape _ (List.mem_of_getElem? hj))
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr2
        | _ => simp [Entry.event?] at hpr2
      | _ => simp [Event.tx?] at heq2
    have hfs_eq : finSeqOf tx1.seg = fs := by
      have hsp : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      have htx_sp : txs (proj tr) = txs (proj (tr.take k)) ++ [tx1] ++ txs (proj (tr.drop (k + 1))) := by
        rw [hsp]; simp [txs, List.filterMap_append, Event.tx?]
      unfold ourFinSeq at hnone_k; rw [Option.map_eq_none_iff] at hnone_k
      have hof' : ourFinSeq (proj tr) = some (finSeqOf tx1.seg) := by
        unfold ourFinSeq; rw [htx_sp, List.find?_append, List.find?_append, hnone_k]; simp [hf1, hr1]
      rw [hof'] at hof; exact Option.some.inj hof
    obtain ⟨hnxt_k, hsb_k⟩ := hinv_pre k (by omega) hnone_k
    -- Obtain `SendOk` at `k`
    have hmem_p : (proj (tr.take k), Event.sent tx1) ∈ withPrefix (proj tr) := by
      have hsp : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      rw [hsp]
      have hget : (proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)))[(proj (tr.take k)).length]? =
          some (.sent tx1) := by simp
      simpa [List.take_append_of_le_length (le_refl _)] using
        withPrefix_take_snoc_ev _ (proj (tr.take k)).length (.sent tx1) hget
    have hevOk := hEvs _ hmem_p
    have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
    have hkf : keepAliveForm (sndState a (proj (tr.take k))) tx1.seg = false := by
      unfold keepAliveForm; simp [Segment.segLen, hf1]
    unfold SendSequenceOk at hseqOk
    rw [hkf] at hseqOk; simp only [Bool.false_eq_true, ↓reduceIte] at hseqOk
    have hsyn_f : tx1.seg.header.flags.syn = false := by
      cases hs : tx1.seg.header.flags.syn
      · rfl
      · have := (hseqOk hr1).1 hs; rw [hf1] at this; cases this
    have hss1 : streamSend a (proj (tr.take k)) tx1.seg = true := by
      unfold streamSend; simp [hr1, hkf]
    have hdata_nil : tx1.seg.data = [] := by
      cases hdl : tx1.seg.data with
      | nil => rfl
      | cons _ _ =>
        exfalso
        have h0 := hno_new_data k tx1 m1 hk1 hss1 0 (by rw [hdl]; simp)
        rw [hsb_k] at h0; cases h0
    have hle_fin : le32 (sndState a (proj (tr.take k))).nxt fs = true := by
      have := (hseqOk hr1).2.2 hf1
      rwa [hnone_k, hfs_eq] at this
    have hfin_seq : fs = tx1.seg.header.seq := by
      rw [← hfs_eq]; unfold finSeqOf Segment.segLen; simp [hdata_nil, hf1, hsyn_f]
    have hle_seq : le32 tx1.seg.header.seq (sndState a (proj (tr.take k))).nxt = true :=
      (hevOk.sent_rules.synchronized_form hsyn_f hr1).seq_le_next
    -- Once `iss` is `some i`, `iss` stays `some i` forever (`sndStep` never changes `some _`).
    have hiss_mono : ∀ (xs ys : List Event) (i : UInt32),
        (sndState a xs).iss = some i → (sndState a (xs ++ ys)).iss = some i := by
      intro xs ys i hi
      induction ys using List.reverseRecOn with
      | nil => simpa using hi
      | append_singleton ys e ih =>
        rw [← List.append_assoc]
        exact sndState_iss_snoc_of_some a (xs ++ ys) e ih
    cases hiss_k : (sndState a (proj (tr.take k))).iss with
    | none =>
      exfalso
      have hsyned := (hevOk.sent_rules.synchronized_form hsyn_f hr1).synchronized
      have hps_some : (peerSyn (proj (tr.take k))).isSome = true := by
        unfold synced phase established at hsyned
        cases h0 : peerSyn (proj (tr.take k)) <;> simp only [h0, Option.isSome] at hsyned ⊢
        cases h1 : (ourSyns (proj (tr.take k))).isEmpty <;> simp [h1] at hsyned
      have hsp_p : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      have hk_p_lt : (proj (tr.take k)).length < (proj tr).length := by rw [hsp_p]; simp
      have htk_p : (proj tr).take (proj (tr.take k)).length = proj (tr.take k) := by
        rw [hsp_p, List.append_assoc, List.take_append_of_le_length (le_refl _)]; simp
      have hdisj := owedReplies_head_synAck_of_iss_none hValid hne (proj (tr.take k)).length hk_p_lt
        (by rw [htk_p]; exact hiss_k)
      rw [htk_p] at hdisj
      rcases hdisj with ⟨hpn, _⟩ | ⟨_, rsts, rest, how_cons, hrsts⟩
      · rw [Option.isNone_iff_eq_none.mp hpn] at hps_some; cases hps_some
      · have noFallback (head : Reply) (rest : List Reply) :
            retryAckForm a (proj (tr.take k)) tx1.seg (head :: rest) = false := by
          apply Bool.eq_false_iff.mpr
          intro retry
          exact Bool.noConfusion (hf1.symm.trans (Replies.retryAckForm_fin_false retry))
        have hrul := hevOk.2.2.2.2.2.2.2.1.2.2.1
        rw [how_cons] at hrul
        cases rsts with
        | nil =>
          simp only [List.nil_append, noFallback, Bool.false_eq_true, or_false] at hrul
          rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
          · unfold TcpProtoSpec.ReplyOk at hrep; rw [hsyn_f] at hrep; cases hrep.1
          · rw [hr1] at hrst; cases hrst
          · rw [hr1] at hrst; cases hrst
        | cons q0 rsts' =>
          obtain ⟨o0, rfl⟩ := hrsts q0 List.mem_cons_self
          simp only [List.cons_append, noFallback, Bool.false_eq_true, or_false] at hrul
          rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
          · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hr1] at hrep; cases hrep.2.2.2.1
          · rw [hr1] at hrst; cases hrst
          · rw [hr1] at hrst; cases hrst
    | some i0 =>
      have hi0_eq : i0 = iss0 := by
        have hsp : proj tr = proj (tr.take k) ++ proj (tr.drop k) := by
          conv_lhs => rw [← List.take_append_drop k tr]
          unfold proj; exact List.filterMap_append
        have h1 := hiss_mono (proj (tr.take k)) (proj (tr.drop k)) i0 hiss_k
        rw [← hsp, hiss] at h1; exact (Option.some.inj h1).symm
      subst hi0_eq
      have hnxt0 := hnxt_k i0 hiss_k
      rw [hnxt0] at hle_fin hle_seq
      have hfs_i1 : fs = i0 + 1 := by
        rw [hfin_seq] at hle_fin ⊢
        by_contra hne
        have hlt1 : lt32 (i0 + 1) tx1.seg.header.seq = true := by
          unfold le32 at hle_fin
          have hbf : ((i0 + 1) == tx1.seg.header.seq) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          rwa [hbf, Bool.false_or] at hle_fin
        have := le32_not_lt32_local hle_seq
        rw [hlt1] at this; cases this
      rw [hfs_i1] at hofa
      have hlt_f : lt32 (i0 + 1) i0 = false := by
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        unfold TcpProtoSpec.Before.lt32
        have hsub : i0 - (i0 + 1) = (0 - 1 : UInt32) := by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
          have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
          have h1 : (1 : UInt32).toBitVec.toNat = 1 := by decide
          rw [h0, h1]
          have := i0.toBitVec.isLt; omega
        rw [hsub]; decide
      dsimp only at hofa
      rw [hlt_f] at hofa; cases hofa

/-- On any `TimeWait` row under `TcpTopRel`, the send side is completely clean
(`send.una = send.max`, `send.next = send.una`, `send.buffer.len = 0`),
`keep_alive_at = FAR`, `timers.idle = user_timeout_at`, `recv.fin = true`, and
`le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true`. -/
theorem timeWait_send_facts
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    row.send.una = row.send.max ∧
    row.send.next = row.send.una ∧
    row.send_buffer.len = 0#usize ∧
    row.keep_alive_at = seq.FAR ∧
    row.timers.idle = row.user_timeout_at ∧
    row.recv.fin = true ∧
    le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true ∧
    row.send.iss.val < row.send.una.val ∧
    ∃ at', row.send.fin = conn.Fin.Sent at' ∧
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val) ∧ at'.val < row.send.una.val := by
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf := hRows.slot_wf i row hslot
  have hiss_le_una := (hwf.connected h4t).iss_le_una
  have huna_le_nxt := (hwf.connected h4t).una_le_next
  have hnxt_le_max := (hwf.connected h4t).next_le_max
  have hmax_diff := (hwf.connected h4t).send_room
  have hfin_wf := (hwf.connected h4t).fin_sent
  have hstate := hrmi.state_sync h4t
  rw [htw] at hstate
  have hofa : ourFinAcked inc.agreed inc.proto = true := hstate.2.2.2
  have htw_proto : timeWait inc.agreed inc.proto = true := hstate.1
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.latest
  obtain ⟨_, _, _, het0⟩ := (hR.1 (slotRecordId i row) hact.in_names).incOk inc hinc_mem
  have hvalid0 := het0.valid_trace
  have hsyns_ne : ourSyns inc.proto ≠ [] := ourFinAcked_implies_ourSyns_ne_nil hvalid0 hofa
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    exact hsyns_ne (hrmi.unsent_syn_no_syns h4t heq).1
  have hsnd := hrmi.snd_sync h4t hiss_lt_max
  have hfin_ne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
  obtain ⟨at', hfin_sent⟩ : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    cases hfn : row.send.fin with
    | None => exact absurd hfn hfin_ne
    | Queued =>
      have hof_none := (hrmi.fin_sent_iff h4t).2 (Or.inr hfn)
      unfold ourFinAcked at hofa; rw [hof_none] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hof_eq : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
    (hrmi.fin_sent_iff h4t).1 at' hfin_sent
  have hlt_at_una : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat row.send.una.val) = true := by
    unfold ourFinAcked at hofa; rw [hof_eq, hsnd.2.1] at hofa; exact hofa
  have hwr_le := written_le_sentNew_of_endpoint het0 hof_eq
  have hwr_eq := hrmi.written_eq h4t
  have htext_le : textStart row + row.send_buffer.len.val ≤ max row.send.max.val (textStart row) := by omega
  have hat_lt_una : at'.val < row.send.una.val := by
    by_contra hge
    have hle_at : row.send.una.val ≤ at'.val := by omega
    have hat_eq : at'.val = textStart row + row.send_buffer.len.val := (hfin_wf at' hfin_sent).1 hle_at
    have hdiff_lt : at'.val - row.send.una.val < 2 ^ 31 := by
      unfold textStart at htext_le hat_eq; omega
    have hle32 : le32 (UInt32.ofNat row.send.una.val) (UInt32.ofNat at'.val) = true := by
      rw [← TcpProtoSpec.SerialEquivalence.le32_eq]
      unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32
      have hsub : (UInt32.ofNat at'.val - UInt32.ofNat row.send.una.val).toNat = at'.val - row.send.una.val := by
        rw [UInt32.toNat_sub]
        have h1 : (UInt32.ofNat at'.val).toNat = at'.val % 2 ^ 32 := UInt32.toNat_ofNat'
        have h2 : (UInt32.ofNat row.send.una.val).toNat = row.send.una.val % 2 ^ 32 := UInt32.toNat_ofNat'
        rw [h1, h2]
        omega
      by_cases heq : UInt32.ofNat row.send.una.val = UInt32.ofNat at'.val
      · simp [heq]
      · have hpos : 0 < at'.val - row.send.una.val := by
          by_contra h0; exact heq (congrArg UInt32.ofNat (by omega))
        rw [hsub]; simp only [hpos, decide_true, Bool.true_and]
        exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (by omega)))
    have := le32_not_lt32_local hle32
    rw [hlt_at_una] at this; cases this
  have hbuf0 : row.send_buffer.len.val = 0 := (hfin_wf at' hfin_sent).2 hat_lt_una
  have hmax_le := hRows.send_max_le_buf i row hslot h4t
  rw [hfin_sent] at hmax_le
  have hnot_le_at : ¬ row.send.una.val ≤ at'.val := by omega
  simp only [hnot_le_at, ↓reduceIte, hbuf0, Nat.add_zero] at hmax_le
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    by_contra hge
    have huna_eq_iss : row.send.una.val = row.send.iss.val := by omega
    have hsb := hrmi.send_buf_bytes h4t
    dsimp only at hsb
    rw [hfin_sent] at hsb
    simp only [hat_lt_una, ↓reduceIte, hbuf0, Nat.add_zero] at hsb
    have hoff0 : textStart row - (row.send.iss.val + 1) - 1 = 0 := by
      unfold textStart; omega
    have hwr0 : written (entries inc.log) = 0 := by
      unfold written; rw [hsb.1, hoff0]
    have hne := ourFinAcked_una_ne_iss_of_written_zero het0 hrmi.not_ended hwr0 hofa hsnd.1
    apply hne
    change (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.iss.val
    rw [hsnd.2.1, huna_eq_iss]
  have huna_eq_max_val : row.send.una.val = row.send.max.val := by
    unfold textStart at hmax_le; omega
  have huna_eq_max : row.send.una = row.send.max := UScalar.eq_of_val_eq huna_eq_max_val
  have hnxt_eq_una : row.send.next = row.send.una := UScalar.eq_of_val_eq (by omega)
  have hbuf_eq0 : row.send_buffer.len = 0#usize := UScalar.eq_of_val_eq hbuf0
  have hidle_ex := hNb.idle_deadlines_exact i row hslot
  have hka_far : row.keep_alive_at = seq.FAR := by
    cases hid : row.idle with
    | Off => exact (hidle_ex.2.2.1 hid).1
    | On =>
      have h1 := (hidle_ex.2.2.2.1 hid).1
      have hkd : keepAliveDeadline row = seq.FAR.val := by
        unfold keepAliveDeadline; simp [htw]
      exact UScalar.eq_of_val_eq (h1.trans hkd)
  have hidle_eq : row.timers.idle = row.user_timeout_at := by
    apply UScalar.eq_of_val_eq
    rw [hidle_ex.1, hka_far]
    have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    have hb := row.user_timeout_at.hBounds; change row.user_timeout_at.val < 2 ^ 64 at hb
    omega
  have hrecv_fin : row.recv.fin = true := by
    obtain ⟨rs, _, _, _, _, hpf_eq, _⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
    unfold timeWait at htw_proto
    have hpf_some : (peerFinSeq inc.agreed inc.proto).isSome = true :=
      (Bool.and_eq_true _ _ |>.mp htw_proto).2
    rw [← hpf_eq]; exact hpf_some
  have hsnd_le : le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true := by
    rw [hsnd.2.1, hsnd.2.2.1, huna_eq_max_val]; unfold le32; simp
  exact ⟨huna_eq_max, hnxt_eq_una, hbuf_eq0, hka_far, hidle_eq, hrecv_fin, hsnd_le,
    hiss_lt_una, at', hfin_sent, hof_eq, hat_lt_una⟩

/-- The live TIME-WAIT record supplies the peer FIN and the negotiated
timestamp used to classify a fresh SYN. -/
theorem time_wait_freshness_history
    {M B R O S : Type} {mem : memory.Memory M B R O S} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M B R O S} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn B R} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws host cs l i row inc) (timeWait : row.state = .TimeWait) :
    TcpProtoSpec.timeWait inc.agreed inc.proto = true ∧
    peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1) ∧
    (tsOkNow inc.agreed inc.proto = true → row.agreed.stamps = .On ∧
      lastTsVal inc.agreed inc.proto = some (UInt32.ofNat row.ts_recent.val)) := by
  have four : HasFourTuple row.state := by rw [timeWait]; trivial
  have sent : row.state ≠ .SynSent := by rw [timeWait]; nofun
  have phaseReads := active.matched.state_sync four
  rw [timeWait] at phaseReads
  obtain ⟨phaseTimeWait, _⟩ := phaseReads
  obtain ⟨recv, receive, receiveNext, _, _, _, _⟩ := active.matched.rcv_sync four sent
  have finPresent := timeWait_peer_fin_present phaseTimeWait
  have finConsumed : recv.finDone = true := by
    cases consumed : recv.finDone
    · simp [peerFinSeq, receive, consumed] at finPresent
    · rfl
  have history := reads.1 (slotRecordId i row) active.in_names
  obtain ⟨_, _, _, endpoint⟩ := history.incOk inc (List.mem_of_getLast? active.latest)
  have fin := TcpLayerTopCloseArriveTwSpec.peerFinSeq_eq_next_sub_one
    (fun _ member => endpoint.valid_trace.event_ok member) receive finConsumed
  refine ⟨phaseTimeWait, receiveNext ▸ fin, ?_⟩
  intro timestamps
  have agreed := tsOkNow_agreed timestamps
  obtain ⟨_, _, _, stamps, _, _⟩ := active.matched.agreed_sync four sent
  have on : row.agreed.stamps = .On := by
    rw [agreed] at stamps
    cases h : row.agreed.stamps <;> simp [h] at stamps ⊢
  obtain ⟨timestampExists, _, _, _, _, _, timestampFields⟩ := active.matched.ts_sync four on
  refine ⟨on, ?_⟩
  cases timestamp : tsState inc.agreed inc.proto with
  | none =>
    have recorded := timestampExists sent
    rw [timestamp] at recorded
    cases recorded
  | some value =>
    obtain ⟨recent, _⟩ := timestampFields value timestamp
    exact (lastTsVal_of_state timestamp).trans (congrArg some recent)

theorem timeWait_send_clean
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    row.send.una = row.send.max ∧
    row.send.next = row.send.una ∧
    row.send_buffer.len = 0#usize ∧
    row.keep_alive_at = seq.FAR ∧
    row.timers.idle = row.user_timeout_at ∧
    row.recv.fin = true ∧
    le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true := by
  obtain ⟨una, next, empty, keepAlive, idle, fin, ordered, _, _⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  exact ⟨una, next, empty, keepAlive, idle, fin, ordered⟩

#print axioms TcpLayerTopCloseArriveCommon.timeWait_send_clean
end TcpLayerTopCloseArriveCommon
