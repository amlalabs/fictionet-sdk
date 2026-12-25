import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.NothingLeft.LastFin
import TcpLayer.Lemmas.NothingLeft.PutOff

/-! # Once the host has no segment left, a FIN that may go was put off

RFC 9293 3.10.4: CLOSE is queued "until all preceding SENDs have been segmentized, then form a FIN segment
and send it". After a `prepare` with no segment, a connection with nothing in flight and nothing queued
before its FIN is one the layer below put off at this very time.

* SND.WND (`peerAckWindow`) is open and the highest edge the peer offered lies past SND.UNA, in every
  reading: where the SYNs of the peer disagree about Window Scale two readings may scale it differently.
* The other arm is RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment "the sending TCP
  will then be able to send a new packet only when the retransmit timer expires". The host keeps that in
  `ecn.timer_hold` (`plan_ecn_hold`, output.rs). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

theorem nothing_left_fin (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (noText : queued inc.agreed (entries inc.log) = 0)
    (asked : (entries inc.log).any Entry.closeCall = true) (noFin : ourFinSeq inc.proto = none)
    (room : ∀ ds, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) ds (tcpCookieTags cookieKey) → ∀ d, (ds nm).getLast? = some d →
      ∃ base window edge, peerAckWindow d.agreed d.proto = some (base, window) ∧ 0 < window ∧
        maxOfferedEdge d.agreed d.proto = some edge ∧ lt32 (sndState d.agreed d.proto).una edge = true) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es)) ∨
    ∃ i row, SlotSome mem s' i row ∧ slotRecordId i row = nm ∧ row.ecn.timer_hold = true := by
  rw [TcpTop.clock_of_rel rel]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨own, reads₀, rows, -, due⟩ := inv'.toRel.witness
  have past : phase inc.agreed inc.proto ≠ .start := by
    rw [phase_synchronized_of_established open_]; exact nofun
  obtain ⟨i, row, inc₀, active, rfl, four, proto, sends, closes⟩ :=
    row_of_open inv'.toRel reads₀ rows reads named member live (holds_tcb live (.inl past))
  cases hold : row.ecn.timer_hold with
  | true => exact .inr ⟨i, row, active.1, rfl, hold⟩
  | false =>
    refine .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1 ?_)
    obtain ⟨-, una, nxt, syn⟩ := Uniq.sndState_core_eq inc₀.agreed inc.agreed proto
    have acked : (sndState inc.agreed inc.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
    have idle₀ := una.trans (idle.trans nxt.symm)
    have noFin₀ := (Uniq.ourFinSeq_protoRel proto).trans noFin
    obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
    have offset := (Uniq.saysSame_of_protoRel trace₀.valid_trace trace.valid_trace proto
      (rows.all_syns_ws _ named inc₀ (List.mem_of_getLast? active.2.2.1))).acked
    have text : queued inc₀.agreed (entries inc₀.log) = 0 := by
      have here := sent_is_acked trace₀.1 trace₀.events_ok (syn.trans acked) idle₀ noFin₀
      have there := sent_is_acked trace.1 trace.events_ok acked idle noFin
      unfold queued written at noText ⊢
      rw [sends, here]
      rw [there] at noText
      exact (congrArg _ offset).trans noText
    obtain ⟨_, _, _, seen, wide, offered, ahead⟩ := room own reads₀ inc₀ active.2.2.1
    exact fin_owed rows due active four (syn.trans acked) idle₀ text (closes.trans asked) noFin₀ seen wide offered ahead
      hold

end TcpTop
