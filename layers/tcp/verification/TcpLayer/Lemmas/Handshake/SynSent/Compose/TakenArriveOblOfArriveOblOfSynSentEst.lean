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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentCrossingArrive
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-! ## Section 3: Bridge B & C (`ArriveObl → TakenArriveObl` for `SynSent → SynReceived / Established / CloseWait`) -/

private theorem rxs_nil_of_no_rx {p : List Event}
    (h : ∀ e ∈ p, match e with | .received _ => False | _ => True) :
    rxs p = [] := by
  unfold rxs
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have hne := h e he
  cases e with
  | received _ => exact False.elim hne
  | _ => rfl

private theorem peerSyn_none_of_no_rx {p : List Event}
    (h : ∀ e ∈ p, match e with | .received _ => False | _ => True) :
    peerSyn p = none := by
  unfold peerSyn
  rw [rxs_nil_of_no_rx h]
  rfl

private theorem peerSyn_append_no_rx {p q : List Event}
    (hp : peerSyn p = none)
    (hq : ∀ e ∈ q, match e with | .received _ => False | _ => True) :
    peerSyn (p ++ q) = none := by
  unfold peerSyn at hp ⊢
  have hr : rxs (p ++ q) = rxs p ++ rxs q := List.filterMap_append
  rw [hr, rxs_nil_of_no_rx hq, List.append_nil]
  exact hp

private theorem tail_no_rx_of_suffix {Message : Type}
    {before : Option (Conn Message)} {c₂ : Inc Message} {rest₂ : List (Inc Message)}
    (hL : Linked before ((c₂ :: rest₂).map Inc.toConn))
    (hClean : ∀ c ∈ c₂ :: rest₂, nextStart c.toConn = .listen →
      proj (entries (startPrefix c.agreed c.log)) = [])
    (hStart : c₂.start ≠ .reopened)
    (hPeer : peerSyn c₂.proto = none)
    (hNotReopenEnd : ∀ x, c₂.proto.getLast? = some (.received x) → x.d.action ≠ .reopen)
    (hOwn : ∀ d ∈ rest₂, ∀ e ∈ HostCalls.Uniq.pevs d,
      match e with | .received _ => False | _ => True) :
    ∀ d ∈ c₂ :: rest₂, peerSyn d.proto = none := by
  have hstep : ∀ (prev d : Inc Message) (tail : List (Inc Message)) (bef : Option (Conn Message)),
      Linked bef ((prev :: d :: tail).map Inc.toConn) →
      (∀ c ∈ prev :: d :: tail, nextStart c.toConn = .listen →
        proj (entries (startPrefix c.agreed c.log)) = []) →
      prev.start ≠ .reopened →
      (∀ x, prev.proto.getLast? = some (.received x) → x.d.action ≠ .reopen) →
      (∀ c ∈ d :: tail, ∀ e ∈ HostCalls.Uniq.pevs c,
        match e with | .received _ => False | _ => True) →
      ∀ c ∈ d :: tail,
        c.start ≠ .reopened ∧
        (∀ e ∈ c.proto, match e with | .received _ => False | _ => True) := by
    intro prev d tail
    induction tail generalizing prev d with
    | nil =>
      intro bef hLk hCl hSt hEnd hOw c hc
      have hF : Follows bef prev.toConn d.toConn := hLk.1
      obtain ⟨hNsRe, hNsRes⟩ := nextStart_ne_reopened_and_resumed (bef := bef) hSt hEnd
      have hNotRe : d.start ≠ .reopened := by
        intro hre
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRe (heq.symm.trans hre)
        · rw [hre] at hf; cases hf
      have hNotRes : ∀ r, d.start ≠ .resumed r := by
        intro r hres
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRes r (heq.symm.trans hres)
        · rw [hres] at hf; cases hf
      have hcar : proj (entries d.carried) = [] := by
        cases hds : d.start with
        | fresh =>
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = [] at hc0
          rw [hc0]; rfl
        | listen =>
          have hns : nextStart prev.toConn = .listen := by
            rcases hF.2.1 with heq | ⟨h1, h2⟩
            · rw [hds, nextStart_eq_none_of_ne_reopened hSt] at heq; exact heq.symm
            · rw [hds] at h2; cases h2
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = listenCarried prev.agreed prev.log at hc0
          rw [hc0]
          exact listenCarried_proj_eq (hCl prev List.mem_cons_self hns)
        | reopened => exact False.elim (hNotRe hds)
        | resumed r => exact False.elim (hNotRes r hds)
      have hdNoRx : ∀ e ∈ d.proto, match e with | .received _ => False | _ => True := by
        have hdproto : d.proto = HostCalls.Uniq.pevs d := by
          unfold Conn.proto Conn.log HostCalls.Uniq.pevs
          rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
            hcar, List.nil_append]
        rw [hdproto]
        exact hOw d List.mem_cons_self
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨hNotRe, hdNoRx⟩
    | cons d2 tail' ih =>
      intro bef hLk hCl hSt hEnd hOw c hc
      have hF : Follows bef prev.toConn d.toConn := hLk.1
      obtain ⟨hNsRe, hNsRes⟩ := nextStart_ne_reopened_and_resumed (bef := bef) hSt hEnd
      have hNotRe : d.start ≠ .reopened := by
        intro hre
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRe (heq.symm.trans hre)
        · rw [hre] at hf; cases hf
      have hNotRes : ∀ r, d.start ≠ .resumed r := by
        intro r hres
        rcases hF.2.1 with heq | ⟨_, hf⟩
        · exact hNsRes r (heq.symm.trans hres)
        · rw [hres] at hf; cases hf
      have hcar : proj (entries d.carried) = [] := by
        cases hds : d.start with
        | fresh =>
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = [] at hc0
          rw [hc0]; rfl
        | listen =>
          have hns : nextStart prev.toConn = .listen := by
            rcases hF.2.1 with heq | ⟨h1, h2⟩
            · rw [hds, nextStart_eq_none_of_ne_reopened hSt] at heq; exact heq.symm
            · rw [hds] at h2; cases h2
          have hc0 := hF.2.2
          simp only [hds] at hc0
          change d.carried = listenCarried prev.agreed prev.log at hc0
          rw [hc0]
          exact listenCarried_proj_eq (hCl prev List.mem_cons_self hns)
        | reopened => exact False.elim (hNotRe hds)
        | resumed r => exact False.elim (hNotRes r hds)
      have hdNoRx : ∀ e ∈ d.proto, match e with | .received _ => False | _ => True := by
        have hdproto : d.proto = HostCalls.Uniq.pevs d := by
          unfold Conn.proto Conn.log HostCalls.Uniq.pevs
          rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
            hcar, List.nil_append]
        rw [hdproto]
        exact hOw d List.mem_cons_self
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hNotRe, hdNoRx⟩
      · refine ih d d2 (some prev.toConn) hLk.2
          (fun c0 hc0 => hCl c0 (List.mem_cons_of_mem _ hc0))
          hNotRe
          (fun x hgl _ => False.elim (hdNoRx (.received x) (List.mem_of_getLast? hgl)))
          (fun c0 hc0 => hOw c0 (List.mem_cons_of_mem _ hc0))
          c hc'
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd'
  · exact hPeer
  · cases rest₂ with
    | nil => cases hd'
    | cons d1 tail =>
      exact peerSyn_none_of_no_rx ((hstep c₂ d1 tail before hL hClean hStart hNotReopenEnd hOwn d hd').2)

variable {M Bf Rn Rw Ow : Type}

/-- **Unified Bridge B/C (`ArriveObl → TakenArriveObl` for peer-`<SYN>` transitions):**
if a `.Done` arrival deterministically transitions a sent `SYN-SENT` row at
`slot` into `.SynReceived`, `.Established`, or `.CloseWait` while keeping
`generation` (so `slotRecordId` is unchanged), then any `ArriveObl` proof for it
cannot take the `.offered` branch and must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_peerSyn
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .SynReceived ∨ afterRow.state = .Established ∨
      afterRow.state = .CloseWait)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨out, s', harr', -, hbranch⟩ := hobl
  rw [harr] at harr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj harr')
  rcases hbranch with ⟨es, hrel', hat, hot, -, -⟩ | ⟨-, -, -, es, afterRel, -, -⟩
  · exact ⟨after, es, harr, hrel', hat, hot⟩
  · exfalso
    obtain ⟨hown, -⟩ := silent_own_of_offered rel.kept afterRel.kept
    obtain ⟨cs, reads, rows, -, -⟩ := rel.witness
    obtain ⟨cs', reads', rows', -, -⟩ := afterRel.witness
    have four : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨inc, last, matched, -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
    have four' : HasFourTuple afterRow.state := by
      rcases afterState with hst | hst | hst <;> rw [hst] <;> trivial
    obtain ⟨inc', last', matched', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' afterSelected four'
    let nm := slotRecordId slot row
    have hnmEq : slotRecordId slot afterRow = nm := by
      unfold nm slotRecordId; rw [sameGen]
    rw [hnmEq] at last' matched'
    have hph : phase inc.agreed inc.proto = .synSent := by
      have hp := matched.phase_eq
      unfold rowPhase at hp
      rw [state] at hp
      simp only [sent, ↓reduceIte] at hp
      exact hp
    have hnoPeer : peerSyn inc.proto = none :=
      TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have hne : inc.proto ≠ [] := by
      intro hemp
      rw [hemp] at hph
      have hstart0 : phase inc.agreed [] = .start := rfl
      rw [hstart0] at hph
      cases hph
    have hsomePeer' : (peerSyn inc'.proto).isSome = true := by
      have hp := matched'.phase_eq
      unfold rowPhase at hp
      unfold phase established at hp
      cases hps : (peerSyn inc'.proto).isSome
      · exfalso
        simp only [hps, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hp
        rcases afterState with h1 | h1 | h1 <;> rw [h1] at hp <;> dsimp only at hp <;>
          split at hp <;> cases hp
      · rfl
    have hnm1 : nm ∈ names (toHostLog l) := matched.in_names
    have hnm2 : nm ∈ names (toHostLog (l ++ es)) := matched'.in_names
    have hrec1 := reads.1 nm hnm1
    have hrec2_raw := reads'.1 nm hnm2
    have hlogEq : subLog nm (toHostLog (l ++ es)) =
        subLog nm (toHostLog l) ++ subLog nm (toHostLog es) := by
      rw [toHostLog_append, TcpProtoSpec.HostCalls.Uniq.subLog_append]
    have hrec2 : RecReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (subLog nm (toHostLog l) ++ subLog nm (toHostLog es)) (cs' nm)
        (hostStaleOffer (toHostLog (l ++ es)) cs' nm) (hostHandedOff (toHostLog (l ++ es)) cs' nm) := by
      rw [← hlogEq]; exact hrec2_raw
    have hnoRxExt : ∀ e ∈ proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)),
        match e with | .received _ => False | _ => True := by
      have hreads2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog l ++ toHostLog es) cs' (tcpCookieTags cookieKey) := by
        rw [← toHostLog_append]; exact reads'
      exact TcpProtoSpec.HostCalls.Uniq.own_ext_no_received hreads2 hown nm
    obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp last
    have hget : (cs nm)[init.length]? = some inc := by
      rw [hsplit]; simp
    have halign := TcpProtoSpec.HostCalls.Uniq.recReads_proto_align_at hrec1 hrec2
      (rows.reopen_no_syn_data nm hnm1) (rows.listen_start_clean nm hnm1)
    rcases halign init.length inc hget with hemp | ⟨c₂, rest₂, hdrop, hsr, -, hlive⟩
    · exact hne hemp
    obtain ⟨p₂, ext_p, hpr, hc2proto, hc2pevs, hlastInfo⟩ := hlive matched.not_ended
    have hp2Eq : p₂ = inc.proto := by
      rcases hpr with heq | ⟨y₁, _, tail, h1, _, _, _, _, hact, _, _, _, hsyn⟩
      · exact heq.symm
      · exfalso
        rw [h1] at hnoPeer
        unfold peerSyn at hnoPeer
        have hc : (y₁.seg.isSyn && y₁.d.action == .process) = true := by simp [hact, hsyn]
        simp [rxs, Event.rx?, hc] at hnoPeer
    subst p₂
    have hnoProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto := by
      have hincOk := hrec1.2.2.2.2.2.2.2.2 inc (by rw [hsplit]; simp)
      obtain ⟨net0, -, -, htr0⟩ := hincOk
      exact TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
        htr0.events_ok hnoPeer
    have hincStart : inc.start ≠ .reopened := by
      have hrec1Split : RecReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (subLog nm (toHostLog l)) (init ++ [inc])
          (hostStaleOffer (toHostLog l) cs nm) (hostHandedOff (toHostLog l) cs nm) := hsplit ▸ hrec1
      rcases TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc
          hrec1Split hnoProc with h1 | h1 <;> rw [h1] <;> decide
    have hc2Start : c₂.start ≠ .reopened := by
      intro hre
      exact hincStart (hsr.reopened_iff.mpr hre)
    have hflat : ((cs nm).map HostCalls.Uniq.pevs).flatten ++
        proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)) =
        ((cs' nm).map HostCalls.Uniq.pevs).flatten := by
      rw [← proj_entries_flatten_pevs, ← proj_entries_flatten_pevs,
        ← hrec1.2.2.2.2.2.1, ← hrec2.2.2.2.2.2.1,
        List.map_append, TcpProtoSpec.HostCalls.Uniq.entries_append,
        TcpProtoSpec.HostCalls.Uniq.proj_append]
    have htakePevs : ((cs' nm).take init.length).map HostCalls.Uniq.pevs =
        init.map HostCalls.Uniq.pevs := by
      have hlenDrop : init.length < (cs' nm).length := by
        by_contra hge
        have hnil : (cs' nm).drop init.length = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [hnil] at hdrop; cases hdrop
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt hlenDrop)]
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_take]
        have hkInit : k < init.length := by simpa using h2
        have hgetK : (cs nm)[k]? = some init[k] := by
          rw [hsplit, List.getElem?_append_left hkInit, List.getElem?_eq_getElem hkInit]
        have hinitEnded : ended init[k].proto = true := by
          have hL1 := hrec1.2.1
          rw [hsplit, List.map_append, List.map_singleton] at hL1
          exact linked_init_ended hL1 k init[k].toConn
            (by rw [List.getElem?_map, List.getElem?_eq_getElem hkInit]; rfl)
        have hneK : init[k].proto ≠ [] := by
          intro h0; rw [h0, ended_nil_false] at hinitEnded; cases hinitEnded
        rcases halign k init[k] hgetK with h0 | ⟨c2k, rest2k, hdropK, -, hclK, -⟩
        · exact False.elim (hneK h0)
        · have hget2K : (cs' nm)[k]? = some c2k := by
            have := congrArg List.head? hdropK
            simpa [List.head?_drop] using this
          have hc2kEq : (cs' nm)[k] = c2k := by
            rw [List.getElem?_eq_getElem (Nat.lt_trans hkInit hlenDrop)] at hget2K
            exact Option.some.inj hget2K
          rw [hc2kEq]
          exact (hclK hinitEnded).2
    have htailEq : proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)) =
        ext_p ++ (rest₂.map HostCalls.Uniq.pevs).flatten := by
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hsplit, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        List.append_assoc] at hflat
      conv at hflat => rhs; rw [hcs'split]
      rw [List.map_append, List.flatten_append, htakePevs, List.map_cons, List.flatten_cons,
        hc2pevs, List.append_assoc] at hflat
      exact List.append_cancel_left (List.append_cancel_left hflat)
    have hExtNoRx : ∀ e ∈ ext_p, match e with | .received _ => False | _ => True :=
      fun e he => hnoRxExt e ((hlastInfo last).1 e he)
    have hRestNoRx : ∀ d ∈ rest₂, ∀ e ∈ HostCalls.Uniq.pevs d,
        match e with | .received _ => False | _ => True := by
      intro d hd e he
      refine hnoRxExt e ?_
      rw [htailEq]
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨HostCalls.Uniq.pevs d,
        List.mem_map.mpr ⟨d, hd, rfl⟩, he⟩)
    have hc2Peer : peerSyn c₂.proto = none := by
      rw [hc2proto]
      exact peerSyn_append_no_rx hnoPeer hExtNoRx
    have hc2NotReopen : ∀ x, c₂.proto.getLast? = some (.received x) → x.d.action ≠ .reopen := by
      intro x hgl hact
      rw [hc2proto] at hgl
      cases hext : ext_p with
      | nil =>
        rw [hext, List.append_nil] at hgl
        have hend : ended inc.proto = true := by
          obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hgl
          rw [hpre, TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact]
          simp
        rw [matched.not_ended] at hend
        cases hend
      | cons _ _ =>
        rw [hext] at hgl
        have hgl2 : (inc.proto ++ ext_p).getLast? = ext_p.getLast? := by
          rw [hext]; exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [← hext] at hgl
        rw [hgl2] at hgl
        exact hExtNoRx (.received x) (List.mem_of_getLast? hgl)
    obtain ⟨bef, hLkSuf⟩ : ∃ bef, Linked bef ((c₂ :: rest₂).map Inc.toConn) := by
      have hL2 := hrec2.2.1
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hcs'split, List.map_append] at hL2
      exact linked_suffix hL2
    have hCleanSuf : ∀ c ∈ c₂ :: rest₂, nextStart c.toConn = .listen →
        proj (entries (startPrefix c.agreed c.log)) = [] := by
      intro c hc hns
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      exact rows'.listen_start_clean nm hnm2 c (by rw [hcs'split]; exact List.mem_append_right _ hc) hns
    have hAllPeer := tail_no_rx_of_suffix hLkSuf hCleanSuf hc2Start hc2Peer hc2NotReopen hRestNoRx
    have hinc'Mem : inc' ∈ c₂ :: rest₂ := by
      have hcs'split : cs' nm = (cs' nm).take init.length ++ c₂ :: rest₂ := by
        rw [← hdrop, List.take_append_drop]
      rw [hcs'split, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at last'
      exact List.mem_of_getLast? last'
    have hnoPeer' := hAllPeer inc' hinc'Mem
    rw [hnoPeer'] at hsomePeer'
    cases hsomePeer'

/-- **Bridge B (`ArriveObl → TakenArriveObl` for crossing `<SYN>`):** if a
`.Done` arrival deterministically transitions a sent `SYN-SENT` row at `slot`
into `.SynReceived` while keeping `generation`, then any `ArriveObl` proof for
it must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_crossing
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .SynReceived)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  takenArriveObl_of_arriveObl_of_synSent_peerSyn rel selected state sent harr afterSelected
    (.inl afterState) sameGen hobl

/-- **Bridge C (`ArriveObl → TakenArriveObl` for `<SYN,ACK>` to `ESTABLISHED` / `CLOSE-WAIT`):**
if a `.Done` arrival deterministically transitions a sent `SYN-SENT` row at
`slot` into `.Established` or `.CloseWait` while keeping `generation`, then any
`ArriveObl` proof for it must be a `TakenArriveObl`. -/
theorem takenArriveObl_of_arriveObl_of_synSent_est
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {slot : Usize} {row afterRow : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (afterSelected : SlotSome mem after slot afterRow)
    (afterState : afterRow.state = .Established ∨ afterRow.state = .CloseWait)
    (sameGen : afterRow.generation = row.generation)
    (hobl : ArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  takenArriveObl_of_arriveObl_of_synSent_peerSyn rel selected state sent harr afterSelected
    (.inr afterState) sameGen hobl

#print axioms takenArriveObl_of_arriveObl_of_synSent_peerSyn
#print axioms takenArriveObl_of_arriveObl_of_synSent_crossing
#print axioms takenArriveObl_of_arriveObl_of_synSent_est
end TcpLayerTopHandshakeSynSentCompose
