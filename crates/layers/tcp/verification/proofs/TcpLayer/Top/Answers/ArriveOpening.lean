import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Survive.TickTimed
import TcpLayer.Lemmas.Close.Arrive.Common.RecordOwes
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.RowsInvPlus.Host.ResetsBeforeAnswer
import TcpLayer.Top.Join.ResolutionArrival

/-! # Every arrival is taken, or left for want of room for a reset

A segment that asks to open waits for the resets owed for its pair to go to the queue. Then it is answered as any other
segment. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost TcpLayerTopAssembly TcpLayerTopCloseArriveCommon
open TcpLayerTopRowsInvPlusPrepare TcpLayerTopArriveOver TcpLayerTopRowsInvPlusArriveSynSent
open TcpLayerTopJoin
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersProgressWrap (OwesReset)
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram DatagramSharedASliceU8.addresses)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}

/-- A segment that asks to open: its ports, its pair, and the resets it waits for. -/
private theorem opening_spec {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} {bytes : Slice U8}
    (data : DatagramSharedASliceU8.datagram d = ok bytes) (asks : asks_to_open bytes = ok true) (h : List LayerEv) :
    ∃ src dst source destination ends, DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some (TcpEffect.endpointsNetwork d.endpoints)) ∧
      TcpEffect.portsOf bytes = ok (source, destination) ∧
      UInt16.ofNat source.val = (parseHeader (tcpOcts bytes.val)).srcPort ∧
      UInt16.ofNat destination.val = (parseHeader (tcpOcts bytes.val)).dstPort ∧
      (parseHeader (tcpOcts bytes.val)).flags.rst = false ∧
      ends_of (TcpEffect.endpointsNetwork d.endpoints) source destination = ok ends ∧
      ∀ {l st first}, owedState l = some st → first ≠ [] → first.Sublist st.aborts →
        (∀ a ∈ first, a.2.pair = endsToPair ends) →
        SynBehindResets l (tcpReading.below (downs h) (.record (.Upward (.Transport protocol d)))) st first := by
  obtain ⟨_, run, opens⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  obtain ⟨whole, syn, rst, ack⟩ := opens.mp (Library.ok_inj (run.symm.trans asks))
  obtain ⟨source, destination, ports, sourcePort, destinationPort⟩ :=
    TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes) (by simp only [fixedHeaderLen] at whole; omega)
  obtain ⟨src, dst, addresses, network, -⟩ := TcpEffect.typed_network d
  obtain ⟨input, below, octets, families⟩ := TcpLayerTopCloseArriveUntaken.below_transport_eq h protocol d addresses network data
  obtain ⟨ends, named, local_, remote⟩ := TcpLayerTopDataTake.ends_of_spec (TcpEffect.endpointsNetwork d.endpoints) source
    destination
  refine ⟨src, dst, source, destination, ends, addresses, network, ports, sourcePort, destinationPort, rst, named,
    fun state some_ sub pairs => ⟨state, some_, sub, ?_⟩⟩
  rw [below]
  dsimp only
  rw [octets]
  refine ⟨syn, ack, rst, fun a there => (pairs a there).trans ?_⟩
  obtain ⟨remoteAddress, localAddress, -⟩ := pair_addrs_and_network_of_match (ends := ends) families (by
    rw [TcpEffect.ends_of_eq] at named
    cases net : TcpEffect.endpointsNetwork d.endpoints <;> rw [net] at named <;> cases Library.ok_inj named <;>
      exact ⟨rfl, rfl⟩)
  rw [← localAddress, ← remoteAddress, ← sourcePort, ← destinationPort, ← local_, ← remote]
  rfl

/-- The host left the arrival `b` in the state `t`, reached by the resets that go before the answer: with a reply in its
queue, when the segment may owe a reset, or without room in the queue for the resets that `b` waits for. -/
structure LeftAt (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s t : Tcp M Bf Rn Rw Ow)
    (l es : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) : Prop where
  reached : t = s ∨ ∃ endpoints bytes ready, Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)
  rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t (l ++ es) h
  at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es
  busy : 0 < t.owed_len.val ∧ MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (tcpCookieTags cookieKey) (l ++ es) (tcpReading.below (downs h) (.record b)) ∨
    ∃ st first, SynBehindResets (l ++ es) (tcpReading.below (downs h) (.record b)) st first ∧
      ((owedLaw laws).view t.owed).length < st.replies.length + first.length
  retired : RetiresWaits mem s t es

/-- An arrival taken, or left by a host that has a reply or a reset to send. -/
def TakenOrLeft (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (b : Bl) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ s' es ev, (tcpTakes mem).arrive s now b = ok (.Done, s') ∧
    (TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [ev]) ∧ RetiresWaits mem s s' es) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    (ev = .below b ∨ ev = .offered b ∧ HeldBack (tcpTakes mem) s now ∧
      r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
      ∃ t before after, es = before ++ after ∧ LeftAt mem laws config key cookieKey deviceMtu s t l before h now b)

/-- **Every arrival returns, and it is taken or left.** `ready` is what answers a segment after the resets of its pair,
`live` that it takes a segment for a connection that its next tick does not end, and `back` that a host with a reply or a
reset to send holds something back. -/
theorem arrive_taken_or_left {b : Bl}
    (ready : ∀ {s l}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b)
    (live : ∀ {s l protocol d bytes source destination i row},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h → b = .Upward (.Transport protocol d) →
      DatagramSharedASliceU8.datagram d = ok bytes → TcpEffect.portsOf bytes = ok (source, destination) →
      Tcp.find_for mem s (TcpEffect.endpointsNetwork d.endpoints) source destination = ok (some i) →
      SlotSome mem s i row → Lives row (effNow s now) →
      TakenWithWaits mem laws config key cookieKey deviceMtu s l h now b)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (back : 0 < s.owed_len.val ∨ OwesReset mem s (effNow s now) → HeldBack (tcpTakes mem) s now) :
    TakenOrLeft mem laws config key cookieKey deviceMtu s l h now b := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have plain (run : (tcpTakes mem).arrive s now b = Tcp.arrive_ready mem s now b) :
      TakenOrLeft mem laws config key cookieKey deviceMtu s l h now b := by
    obtain ⟨a, s', arrived, -, ⟨es, ⟨rel, retired⟩, at_, fine, -⟩ | ⟨-, owes, control, es, ⟨rel, retired⟩, at_, fine⟩⟩ :=
      ready H <;>
      obtain rfl := TcpEffect.arrive_ready_answer_done mem arrived
    · exact ⟨s', es, _, run.trans arrived, ⟨rel, by simpa only [List.drop_left] using retired⟩, at_, fine, .inl rfl⟩
    · exact ⟨s', es, _, run.trans arrived, ⟨rel, by simpa only [List.drop_left] using retired⟩, at_, fine,
        .inr ⟨rfl, back (.inl owes.1), .inl control, s, [], es, rfl, .inl rfl,
        (List.append_nil l).symm ▸ H, fun _ there => absurd there List.not_mem_nil,
        .inl ⟨owes.1, (List.append_nil l).symm ▸ control⟩, .of_stable (.of_rows (fun _ _ => rfl) rfl)⟩⟩
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => exact plain rfl
  | .Upward (.Transport protocol d) =>
  obtain ⟨bytes, data, -⟩ := TcpLayerTopCloseArriveUntaken.dg_datagram_ok d
  obtain ⟨asks, asked, -⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  have run := TcpEffect.takes_arrive_transport_eq (mem := mem) (s := s) (now := now) protocol d
  simp only [data, bind_ok, asked] at run
  cases asks with
  | false => exact plain run
  | true =>
  obtain ⟨src, dst, source, destination, ends, addresses, network, ports, sourcePort, destinationPort, rst, named, behind⟩ :=
    opening_spec (protocol := protocol) data asked h
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨_, counted, -⟩ := rows.1.count_ok
  obtain ⟨found, lookup⟩ := TcpLayerFindFor.find_for_ok laws.rows s (TcpEffect.endpointsNetwork d.endpoints) source
    destination counted
  obtain ⟨go, t, es₁, before, step⟩ := step_resets_before_answer H deferred now d.endpoints ports named lookup
  simp only [↓reduceIte, before, bind_ok, uncurry_apply_pair] at run
  have ended : (∃ l₁, toHostLog l₁ = toHostLog l ∧
      FoundMayEnd mem laws config key cookieKey deviceMtu { s with clock := effNow s now } l₁ found) →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport protocol d)))) := by
    rintro ⟨l₁, same, i, row, cs, rfl, slot, four, reads, rows, ends⟩
    have := mayOweReset_of_mayEnd (h := h) (proto := protocol) reads rows addresses network data sourcePort destinationPort
      rst (TcpLayerFindFor.find_for_congr_rows rfl (fun _ => rfl) lookup) slot four ends
    simpa only [MayOweReset, same] using this
  cases go with
  | false =>
    refine ⟨t, es₁, _, run, ⟨tcpTopInvPlus_of_offered step.rel, step.retired⟩, step.at_, step.fine,
      .inr ⟨rfl, back (step.owes (.inl rfl)),
      step.record.imp ended fun ⟨st, first, state, some_, sub, pairs, _⟩ => ⟨st, first, behind state some_ sub pairs⟩,
      t, es₁, [], (List.append_nil es₁).symm, .inr ⟨_, _, _, before⟩, step.rel, step.at_, .inr ?_, step.retired⟩⟩
    obtain ⟨st, first, state, some_, sub, pairs, over⟩ := step.noRoom rfl
    exact ⟨st, first, behind state some_ sub pairs, over⟩
  | true =>
  -- What the answer logs comes after the events of the step.
  have after {s' : Tcp M Bf Rn Rw Ow} {es₂ : List (CallsEv Msg)} {ev : LayerEv}
      (arrived : Tcp.arrive_ready mem t now (.Upward (.Transport protocol d)) = ok (.Done, s'))
      (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es₁ ++ es₂) (h ++ [ev]))
      (retired : RetiresWaits mem t s' es₂)
      (at_ : r.At (r.clock (l ++ es₁) now) es₂)
      (fine : OnTime r (l ++ es₁) es₂ (r.clock (l ++ es₁) now) (r.clock (l ++ es₁) now))
      (is : ev = .below (.Upward (.Transport protocol d)) ∨ ev = .offered (.Upward (.Transport protocol d)) ∧
        HeldBack (tcpTakes mem) s now ∧
        r.controlOnly l (tcpReading.below (downs h) (.record (.Upward (.Transport protocol d)))) ∧
        ∃ before after, es₁ ++ es₂ = before ++ after ∧
          LeftAt mem laws config key cookieKey deviceMtu s t l before h now (.Upward (.Transport protocol d))) :
      TakenOrLeft mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport protocol d)) := by
    rw [clock_append_at step.at_] at at_ fine
    exact ⟨s', es₁ ++ es₂, ev, run.trans arrived,
      ⟨by rwa [← List.append_assoc], step.retired.append retired
        ((RowsKept.refl t).of_arrive_ready (laws := laws) arrived)⟩, at_append step.at_ at_,
      fun known => by simpa [List.append_assoc] using fine (step.fine known),
      is.imp_right fun ⟨same, held, control, left⟩ => ⟨same, held, control, t, left⟩⟩
  have answered (control : MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (tcpCookieTags cookieKey) (l ++ es₁) (tcpReading.below (downs h) (.record (.Upward (.Transport protocol d)))) →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport protocol d))))) :
      TakenOrLeft mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport protocol d)) := by
    obtain ⟨a, s', arrived, -, ⟨es, ⟨rel, retired⟩, at_, fine, -⟩ | ⟨-, owes, may, es, ⟨rel, retired⟩, at_, fine⟩⟩ :=
      ready step.rel <;>
      obtain rfl := TcpEffect.arrive_ready_answer_done mem arrived
    · exact after arrived rel (by simpa only [List.drop_left] using retired) at_ fine (.inl rfl)
    · exact after arrived rel (by simpa only [List.drop_left] using retired) at_ fine
        (.inr ⟨rfl, back (step.owes (.inr owes.1)), .inl (control may), es₁, es, rfl,
        .inr ⟨_, _, _, before⟩, step.rel, step.at_, .inl ⟨owes.1, may⟩, step.retired⟩)
  rcases step.record with ends | same | ⟨i, row, row₁, rfl, slot, four, slot₁, sameEnds, lives⟩
  · exact answered fun _ => ended ends
  · exact answered fun may => by simpa only [MayOweReset, same] using may
  · obtain ⟨_, _, rows₁, -⟩ := step.rel.witness
    have time : effNow t now = effNow s now := UScalar.eq_of_val_eq (by
      rw [effNow_val, step.clock, effNow_val]; omega)
    obtain ⟨s', es, arrived, ⟨rel, retired⟩, at_, fine⟩ := live step.rel rfl data ports
      (TcpLayerTopCloseArriveClosingDueSurvive.find_for_after_same_ends rows₁.1 slot four slot₁ lives.state.four sameEnds lookup)
      slot₁ (time ▸ lives)
    exact after arrived rel (by simpa only [List.drop_left] using retired) at_ fine (.inl rfl)

/-- An arrival returns at a host if what comes after the resets does. -/
theorem arrive_returns_of_ready {b : Bl}
    (ready : ∀ {s l}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ a s', Tcp.arrive_ready mem s now b = ok (a, s'))
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ a s', (tcpTakes mem).arrive s now b = ok (a, s') := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => exact ready H
  | .Upward (.Transport protocol d) =>
  obtain ⟨bytes, data, -⟩ := TcpLayerTopCloseArriveUntaken.dg_datagram_ok d
  obtain ⟨asks, asked, -⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  have run := TcpEffect.takes_arrive_transport_eq (mem := mem) (s := s) (now := now) protocol d
  simp only [data, bind_ok, asked] at run
  cases asks with
  | false =>
    obtain ⟨a, s', arrived⟩ := ready H
    exact ⟨a, s', run.trans arrived⟩
  | true =>
  obtain ⟨_, _, source, destination, _, -, -, ports, -, -, -, named, -⟩ := opening_spec (protocol := protocol) data asked h
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨_, counted, -⟩ := rows.1.count_ok
  obtain ⟨_, lookup⟩ := TcpLayerFindFor.find_for_ok laws.rows s (TcpEffect.endpointsNetwork d.endpoints) source
    destination counted
  obtain ⟨go, t, _, before, step⟩ := step_resets_before_answer H deferred now d.endpoints ports named lookup
  simp only [↓reduceIte, before, bind_ok, uncurry_apply_pair] at run
  cases go with
  | false => exact ⟨_, t, run⟩
  | true =>
    obtain ⟨a, s', arrived⟩ := ready step.rel
    exact ⟨a, s', run.trans arrived⟩

end TcpLayerAnswers
