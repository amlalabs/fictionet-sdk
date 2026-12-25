import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.ButKarn
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A live row in a slot of a host meeting `RowsInv` has its send bounds. -/
theorem rowBounds_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hs : SlotSome mem s i row) : HasFourTuple row.state → RowBounds row := by
  intro hft
  have h2 := ((hrows.slot_wf i row hs).connected hft).iss_le_una
  have h3 := ((hrows.slot_wf i row hs).connected hft).una_le_next
  have h4 := ((hrows.slot_wf i row hs).connected hft).next_le_max
  have h6 := ((hrows.slot_wf i row hs).connected hft).send_room
  exact ⟨h2, le_trans h3 h4, span_of_room h6⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field of `swapFrames` holds for the same row against any log `inc'` of the
same record start and pair (the Agreed may change) when the step keeps every
group of log observers it reads. -/
theorem Fld.log_frame_to (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hf : f.swapFrames = true) (hstart : inc'.start = inc.start) (hpair : inc'.pair = inc.pair)
    (hk : ∀ o ∈ f.logReads, o.KeptTo deviceMtu nm l inc l' inc')
    (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l' nm row inc' := by
  cases f
  case in_names => exact (hk .names (by decide)) nm h
  case not_ended =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.1 h
  case not_awaiting_rst =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.1 h
  case not_pending_abort =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.2.1 h
  case no_abort_call =>
    have k := hk .live (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k.2.2.2.1 h
  case no_pending_obl =>
    have k := hk .obl (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case stream_closed =>
    have k := hk .closures (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case orphan_release =>
    obtain ⟨suffix, logEq⟩ := hk .pfx (by decide)
    intro four notTw hasFin released
    rw [logEq]
    exact (h four notTw hasFin released).append rfl
  case early_last_newest =>
    have k := hk .newest (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact fun hft hlen y hy hle => h hft hlen y (k y hy) hle
  case probe_at_sync =>
    have k := hk .probeLatch (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    dsimp only [Fld.holds, ProbeAtSync] at h ⊢
    intro hft hntw
    obtain ⟨hp1, hp2⟩ := h hft hntw
    refine ⟨?_, fun hf hl => hp2 hf (k.symm.trans hl)⟩
    rcases hp1 with h0 | ⟨h1, h2, h3⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, fun he => ⟨(h3 he).1, k.trans (h3 he).2⟩⟩
  case live_sync =>
    have k := hk .live (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.KeptTo, keptOf] at k kc
    dsimp only [Fld.holds] at h ⊢
    intro hft
    obtain ⟨h1, h2⟩ := h hft
    exact ⟨k.2.2.2.2 h1, fun hss => by rw [kc.2.1]; exact h2 hss⟩
  case alive_sync =>
    have alive := hk .alive (by decide)
    have processed := hk .rxProc (by decide)
    obtain ⟨_, grown⟩ := hk .pfx (by decide)
    simp only [Obs.KeptTo, keptOf] at alive processed
    dsimp only [Fld.holds] at h ⊢
    intro four
    obtain ⟨count, clocks, answered, last, rests⟩ := h four
    rw [alive.1, alive.2.1, alive.2.2, processed.1]
    exact ⟨count, clocks, answered, last, rests.append grown alive.2.1⟩
  case path_room =>
    have k := hk .pathRoom (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact k h
  case ack_owed_read =>
    have ka := hk .ackAllowance (by decide)
    have ko := hk .owed (by decide)
    have ks := hk .ackSince (by decide)
    simp only [Obs.KeptTo, keptOf] at ka ko ks
    dsimp only [Fld.holds] at h ⊢
    intro hft hss hao h0 hno
    rw [ka] at h0
    rw [ko] at hno
    exact ks (h hft hss hao h0 hno)
  case listen_sync =>
    have k := hk .listenLog (by decide)
    simp only [Obs.KeptTo, keptOf] at k
    exact fun hst => k (boundToAddr row.bound) (UInt16.ofNat row.ends.local_port.val) (h hst)
  case ts_sync =>
    have kt := hk .ts (by decide)
    have kb := hk .bytesSent (by decide)
    simp only [Obs.KeptTo, keptOf] at kt kb
    dsimp only [Fld.holds] at h ⊢
    intro hft hs
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hs
    refine ⟨fun hss => kt.1 (p1 hss), p2, p3, fun t => by simpa only [kb] using p4 t,
      by simpa only [kb] using p5, fun t ht => by simpa only [kb] using p6 t ht,
      fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, e1, e2, e3, e4⟩ := kt.2 tc' htc'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, fun hv => q4 (by rw [← e4]; exact hv), q5, q6⟩
  case our_syns_ws =>
    obtain ⟨ours, peers, -, -, crossing, -⟩ := hk .syns (by decide)
    simp only [Fld.holds, OurSynsWs, OurSynsAlike, ours, crossing, peerInitialSyn_of_peerSyns_eq peers] at h ⊢
    exact h
  case cong_sync => exact (hk .congF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case cubic_sync =>
    have ks := hk .syns (by decide)
    have kc := hk .cubicCa (by decide)
    simp only [Obs.KeptTo, keptOf] at ks kc
    intro hft hntw hep
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h hft hntw hep
    exact ⟨ks.2.2.2.2.2.2.trans e1, e2, e3, e4, le_trans e5 (max_le_max kc le_rfl), e6, e7⟩
  case ecn_sync => exact (hk .ecnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case karn_sync => exact (hk .karnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case rcv_sync =>
    have kr := hk .rcv (by decide)
    have ks := hk .sentAcks (by decide)
    simp only [Obs.KeptTo, keptOf] at kr ks
    dsimp only [Fld.holds] at h ⊢
    intro hft hss
    obtain ⟨rs, hrs, hn, hfd, hfn, hpf, hs1, hs2, hq⟩ := h hft hss
    have hok : SentAcksOk inc.agreed inc.proto row.recv.next.val row.recv.edge.val := by
      unfold SentAcksOk; exact ⟨hs1, hs2⟩
    have hok' := ks.2 row.recv.next.val row.recv.edge.val
      ⟨rs, hrs, hn⟩ hok
    unfold SentAcksOk at hok'
    obtain ⟨t1, t2⟩ := hok'
    exact ⟨rs, by rw [kr.1]; exact hrs, hn, hfd, hfn, by rw [kr.2.1]; exact hpf, t1, t2, hq⟩
  case syn_recv_reopen_log =>
    have ks := hk .syns (by decide)
    simp only [Obs.KeptTo, keptOf] at ks
    obtain ⟨-, -, hpeer, -⟩ := ks
    dsimp only [Fld.holds] at h ⊢
    simpa only [reopenedLog, hpeer] using h
  case retrans_sync => exact absurd hf (by decide)
  case agreed_sync => exact absurd hf (by decide)
  case syn_ack_ts_offer => exact absurd hf (by decide)
  case unacked_rx_le => exact absurd hf (by decide)
  all_goals
    simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Obs.KeptTo, keptOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hk
    first
      | simpa only [Fld.holds, hpair, hk] using h
      | simpa only [Fld.holds, hstart, hk] using h

/-- A field holds for the same row after a log step that keeps every group of
log observers it reads. -/
theorem Fld.log_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (hk : ∀ o ∈ f.logReads, o.Kept deviceMtu nm l inc l' sfx)
    (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases hs : f.swapFrames
  case true =>
    exact f.log_frame_to (l := l) (inc := inc) (inc' := Inc.appendOwn inc sfx) hs rfl rfl
      (fun o ho => hk o ho) h
  case false =>
    cases f
    case retrans_sync =>
      have kst := hk .stall (by decide)
      have kp := hk .pfx (by decide)
      have kc := hk .calls (by decide)
      simp only [Obs.Kept, keptOf] at kst kp kc
      have hsnd := hm.snd_sync
      dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
      intro hft hlt
      obtain ⟨hb1, -, hb3⟩ := hb hft
      obtain ⟨si, su, sn, -⟩ := hsnd hft (by omega)
      have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
          (UInt32.ofNat row.send.una.val) = true :=
        outstanding_una_of _ _ _ (by rw [show proj (entries inc.log) = inc.proto from rfl, si]; rfl)
          su sn hlt hb3
      obtain ⟨e1, e2, e3⟩ := kst.2 _ hout
      obtain ⟨s, hs⟩ := kp
      obtain ⟨r1, r2, r3, r4⟩ := h hft hlt
      refine ⟨by rw [e1]; exact r1, r2, fun hw => by rw [e2]; exact r3 hw, fun hrad hrep => ?_⟩
      rw [kc.2.2.2.2.2.2.2.2.1] at hrep
      obtain ⟨k, t, hsame, hreach, hkt⟩ := r4 hrad hrep
      have hkl : k < (entries inc.log).length := hsame.elim (·.1) (·.1)
      refine ⟨k, t, e3 k hsame, ?_, ?_⟩
      · rw [hs, List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
      · rw [hs, List.getElem?_append_left hkl]; exact hkt
    case agreed_sync =>
      simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, Obs.Kept, keptOf] at hk
      simpa only [Fld.holds, appendOwn_agreed, hk] using h
    case syn_ack_ts_offer =>
      have ks := hk .syns (by decide)
      simp only [Obs.Kept, keptOf] at ks
      obtain ⟨e1, e2, -⟩ := ks
      dsimp only [Fld.holds] at h ⊢
      intro hft hu hns hsyn syn hpi
      rw [appendOwn_start, appendOwn_agreed]
      rw [e1] at hsyn
      rw [peerInitialSyn_of_peerSyns_eq e2] at hpi
      obtain ⟨pre, e, hf, hv⟩ := h hft hu hns hsyn syn hpi
      exact ⟨pre, e, by rw [appendOwn_entries]; exact synTaken_find_append hf, hv⟩
    case unacked_rx_le =>
      have kr := hk .rxProc (by decide)
      simp only [Obs.Kept, keptOf] at kr
      obtain ⟨e1, -⟩ := kr
      dsimp only [Fld.holds] at h ⊢
      exact unackedRxLe_quiet h id id (fun _ => ⟨appendOwn_agreed inc sfx, Nat.le_refl _, Nat.le_refl _⟩)
        (proj (entries sfx)) (appendOwn_proto inc sfx)
        (unacked_quiet_of_rxProc (appendOwn_proto inc sfx) e1)
    all_goals exact absurd hs (by decide)

end

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The frame theorem: a step that changes only the row parts in `changed`
and keeps the groups of log observers in `kept` keeps every field of the
match that reads neither; the step proves the touched fields. -/
theorem rowMatchesInc_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept deviceMtu nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.Touched changed kept with
  | true => exact hrest f ht
  | false =>
    have hlog' : ∀ o ∈ f.logReads, o.Kept deviceMtu nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log ht o ho)
    have hrow' : RowAgree f.rowReads row row' :=
      fun p hp => hrow p (Fld.untouched_row ht p hp)
    exact f.row_frame hrow' (f.log_frame hm hb hlog' (rowMatchesInc_field hm f))

/-- The frame theorem for a log extended in place by one event of its own:
`{ inc with own := inc.own ++ [e] }` (`TcpLayerTopRecoverable.extendLast inc e`), the log
`Inc.appendOwn inc [e]`. The step proves the touched fields against `Inc.appendOwn inc [e]`. -/
theorem rowMatchesInc_frame_extendLast {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {e : Ev Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept deviceMtu nm l inc l' [e])
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [e])) :
    RowMatchesInc deviceMtu lwB lwE l' nm row' { inc with own := inc.own ++ [e] } :=
  rowMatchesInc_frame hm hb changed hrow kept hlog hrest

/-- `ack_owed_read` across a step that keeps the row's state and owed ACK, the ACK credit
and the owed replies, and appends no ACK-bearing segment sent without SYN or RST. -/
theorem ackOwedRead_of_kept {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (hst : row'.state = row.state) (hao : row'.ack_owed = row.ack_owed)
    (hka : Obs.ackAllowance.Kept deviceMtu nm l inc l' sfx) (hko : Obs.owed.Kept deviceMtu nm l inc l' sfx)
    (hes : ∀ e ∈ entries sfx, AckSend e = false) :
    Fld.ack_owed_read.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine Fld.ack_owed_read.row_frame (row := row) (fun p hp => ?_)
    (Fld.ack_owed_read.log_frame hm hb (fun o ho => ?_) (rowMatchesInc_field hm _))
  · simp only [Fld.rowReads, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hst
    · exact hao
  · simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact hka
    · exact hko
    · simp only [Obs.Kept, keptOf]
      intro hr
      rw [appendOwn_entries]
      exact readSinceAck_append hes hr

end

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowMatchesInc_frame` across FIN-WAIT-1 to FIN-WAIT-2 (`FinAckMove`): the step keeps every part
outside `changed` but the state, and proves the fields `Fld.TouchedFin` leaves. -/
theorem rowMatchesInc_frame_fin {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p ≠ .state → p.Same row row')
    (hmove : FinAckMove row.state row'.state = true)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept deviceMtu nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.TouchedFin changed kept = true →
      f.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.TouchedFin changed kept with
  | true => exact hrest f ht
  | false =>
    simp only [Fld.TouchedFin, Bool.or_eq_false_iff] at ht
    obtain ⟨hu, hs⟩ := ht
    have hlog' : ∀ o ∈ f.logReads, o.Kept deviceMtu nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log hu o ho)
    have h1 := f.log_frame hm hb hlog' (rowMatchesInc_field hm f)
    cases hst : f.rowReads.contains .state
    · refine f.row_frame (fun p hp => hrow p (Fld.untouched_row hu p hp) ?_) h1
      intro e
      subst e
      have : f.rowReads.contains .state = true := List.contains_iff_mem.mpr hp
      rw [hst] at this
      cases this
    · rw [hst, Bool.true_and, Bool.not_eq_false'] at hs
      exact f.state_frame_fin hs hmove
        (fun p hp hne => hrow p (Fld.untouched_row hu p hp) hne) h1

/-- One field across the generic producer's step: a field `Fld.Needs` does not
name that held of `row` and `inc` holds of `row'` and `inc'`. -/
theorem Fld.step_holds {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (f : Fld)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.KeptTo deviceMtu nm l inc l' inc')
    (keptF : List Fld) (hkept : ∀ f ∈ keptF, FieldKept deviceMtu f nm l l' inc inc')
    (acked : Bool)
    (hack : acked = true →
      row'.send.iss.val < row'.send.una.val ∧ row'.send.una.val ≤ row'.send.max.val)
    (hN : f.Needs changed kept keptF acked row.state row'.state = false)
    (hf : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l' nm row' inc' := by
    cases hoff : f.offIn row'.state
    case true => exact f.off_holds hoff
    cases hoa : (acked && f.offAcked)
    case true =>
      simp only [Bool.and_eq_true] at hoa
      exact f.offAcked_holds hoa.2 (hack hoa.1)
    have hk : f.logKept kept keptF = true ∧ f.rowOk changed row.state row'.state = true := by
      simp only [Fld.Needs, hoff, hoa, Bool.not_false, Bool.true_and, Bool.not_eq_false',
        Bool.and_eq_true] at hN
      exact hN
    have h1 : f.holds deviceMtu lwB lwE l' nm row inc' := by
      have hl := hk.1
      simp only [Fld.logKept, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hl
      rcases hl with hF | ⟨hne, hG⟩
      · exact hkept f hF Bf Rn bR bM eR eM lwB lwE row hf
      · exact f.log_frame_to hne hsame.1 hsame.2 (fun o ho => hlog o (hG o ho)) hf
    simp only [Fld.rowOk, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hk
    rcases hk.2 with (hA | ⟨⟨⟨⟨hb, hn⟩, hn'⟩, hns⟩, hB⟩) | ⟨⟨hb, hc⟩, hB⟩
    · exact f.row_frame (fun p hp => hrow p (hA p hp)) h1
    · refine f.state_frame hb hn hn' hns (fun p hp hne => hrow p ?_) h1
      rcases hB p hp with e | e
      · exact absurd e hne
      · exact e
    · refine f.state_frame_crossing hb hc (fun p hp hne => hrow p ?_) h1
      rcases hB p hp with e | e
      · exact absurd e hne
      · exact e

/-- The generic producer: a step from `row` with log `inc` to `row'` with log
`inc'` (same record start and pair, any Agreed) and call log `l'` keeps
`RowMatchesInc` when it proves the fields `Fld.Needs` leaves. -/
theorem rowMatchesInc_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.KeptTo deviceMtu nm l inc l' inc')
    (keptF : List Fld) (hkept : ∀ f ∈ keptF, FieldKept deviceMtu f nm l l' inc inc')
    (acked : Bool)
    (hack : acked = true →
      row'.send.iss.val < row'.send.una.val ∧ row'.send.una.val ≤ row'.send.max.val)
    (hrest : ∀ f : Fld, f.Needs changed kept keptF acked row.state row'.state = true →
      f.holds deviceMtu lwB lwE l' nm row' inc') :
    RowMatchesInc deviceMtu lwB lwE l' nm row' inc' := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases hN : f.Needs changed kept keptF acked row.state row'.state with
  | true => exact hrest f hN
  | false =>
    exact f.step_holds changed hrow hsame kept hlog keptF hkept acked hack hN
      (rowMatchesInc_field hm f)

/-- `rowMatchesInc_step` from the old row's fields but `karn_sync`
(`RowMatchesIncButKarn`), with the new row's `karn_sync` given (`hkarn`). -/
theorem rowMatchesInc_step_butKarn {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc)
    (hkarn : Fld.karn_sync.holds deviceMtu lwB lwE l' nm row' inc')
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.KeptTo deviceMtu nm l inc l' inc')
    (keptF : List Fld) (hkept : ∀ f ∈ keptF, FieldKept deviceMtu f nm l l' inc inc')
    (acked : Bool)
    (hack : acked = true →
      row'.send.iss.val < row'.send.una.val ∧ row'.send.una.val ≤ row'.send.max.val)
    (hrest : ∀ f : Fld, f.Needs changed kept keptF acked row.state row'.state = true →
      f.holds deviceMtu lwB lwE l' nm row' inc') :
    RowMatchesInc deviceMtu lwB lwE l' nm row' inc' := by
  refine rowMatchesInc_ofFields fun f => ?_
  by_cases hk : f = .karn_sync
  · subst hk; exact hkarn
  cases hN : f.Needs changed kept keptF acked row.state row'.state with
  | true => exact hrest f hN
  | false => exact f.step_holds changed hrow hsame kept hlog keptF hkept acked hack hN (hm f hk)

end
end TcpLayerTopFrame
