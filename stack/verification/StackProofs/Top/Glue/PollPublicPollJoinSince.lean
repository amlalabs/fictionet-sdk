import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollCursorFreshBundle
import StackProofs.Top.Glue.PollNetTraceUdpEnds
import StackProofs.Top.Glue.PollPublicPollJoinStill
import StackProofs.Top.Glue.PollNetTraceStepQuietLink
import StackProofs.Top.Glue.PollPublicPollJoinTimed

/-! # The joined layers from the state where a native step began

The composition of Link, IP, TCP and UDP is proved for any invariants of the four
layers. Here each invariant is the layer's relation with the history it had when the
step began in front. So the composition starts anew at each native step, with nothing
passed yet, and what it says passed is exactly what the step adds to the model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

section Since

variable {S Bl Ab Rq Rd Rf Ur Q A N K E B U W D : Type}

/-- The layer went on from the log `l₀` and the history `h₀`, and `h` passed since. -/
def LayerSince (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (l₀ : List E)
    (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (s : S) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ es, Rel s (l₀ ++ es) (h₀ ++ h)

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}

private theorem LayerSince.of {s : S} {l₀ l es : List E} {h₀ h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (rel : Rel s (l₀ ++ l ++ es) (h₀ ++ h ++ xs)) : LayerSince Rel l₀ h₀ s (h ++ xs) :=
  ⟨l ++ es, by simpa only [List.append_assoc] using rel⟩

private theorem HeldThen.since {s : S} {l₀ l : List E} {h₀ h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (held : HeldThen m r backUp Rel s (l₀ ++ l) (h₀ ++ h) now) :
    HeldOn m backUp (LayerSince Rel l₀ h₀) s h now where
  drop := by
    obtain ⟨s', es, e, r', -⟩ := held.drop
    exact ⟨s', e, .of r'⟩
  held := by
    obtain ⟨o, e, ko⟩ := held.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', -⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', .of r'⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', -⟩ := kr why hw
    exact ⟨k', ek, s'', er, .of r''⟩

/-- A layer that meets its RFC stays lawful when the history before is kept in front. -/
theorem MeetsRfc.lawful_since {al : Bool} {ev : Option (Bl → Prop)}
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev) (l₀ : List E)
    (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    Lawful m api bound back backUp (LayerSince Rel l₀ h₀) sized sizedDown (fun _ => True) (fun _ _ => False)
      (evidenceOk ev) where
  arrive := by
    rintro s h now - b okb ⟨l, rel⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (meets.arrive now b rel)
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -, -, hk, -⟩ | ⟨da, -, -, es, r', -⟩
    · refine .inl ⟨[], fun hne => ?_, fun ha => ?_⟩
      · rw [List.map_nil, List.append_nil]; exact .of (r' hne)
      · have on := HeldThen.since (h := h ++ [.below b]) (l := l ++ es)
          (by simpa only [List.append_assoc] using hk ha)
        subst ha
        simpa [answer] using on
    · exact .inr ⟨da, .of r'⟩
  pull := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨p, s', es, e, r', -⟩ := meets.pull now rel
    exact ⟨p, s', e, .of r'⟩
  call := by
    rintro s h now - q ha ⟨l, rel⟩
    obtain ⟨x, s', es, e, r', -⟩ := meets.call now q ha rel
    exact ⟨x, s', e, .of r'⟩
  header := by
    rintro s h rq ⟨l, rel⟩
    obtain ⟨o, prepared, e, relPrepared, stable, k, -, kn⟩ := meets.header rq rel
    refine ⟨o, prepared, e, ⟨l, relPrepared⟩, stable, fun hd ho => ?_, fun f ho now _ => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now _ out hl hsz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ew, l', d', sd', r', -⟩ := k now out hl hsz
        exact ⟨s', out', ew, l', d', sd', .of r'⟩
      · obtain ⟨g, eg, kg⟩ := ku f selected
        exact ⟨g, eg, fun now _ => .of (kg now).choose_spec.1⟩
    · exact .of (kn f ho now).choose_spec.1
  want := by
    rintro s h now - rq ⟨l, rel⟩
    obtain ⟨s', es, e, r', -⟩ := meets.want now rq rel
    exact ⟨s', e, l ++ es, by simpa only [List.append_assoc] using r'⟩
  prepare := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨o, s', es, e, r', -, k, -⟩ := meets.prepare now rel
    refine ⟨o, s', h, e, .refl h, ⟨l ++ es, by simpa only [List.append_assoc] using r'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, k, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', -⟩ := k out hl
      exact ⟨s'', out', ee, l', l ++ es ++ es', by simpa only [List.append_assoc] using r''⟩
    · obtain ⟨s'', es', eu, r'', -⟩ := ku f
      exact ⟨s'', eu, l ++ es ++ es', by simpa only [List.append_assoc] using r''⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, -⟩ := kd
      exact ⟨s'', ed, l ++ es ++ es', by simpa only [List.append_assoc] using r''⟩
  unblocked := by
    rintro s h ⟨l, rel⟩
    obtain ⟨s', e, r'⟩ := meets.unblocked rel
    exact ⟨s', e, l, r'⟩
  wake := by
    rintro s h ⟨l, rel⟩
    obtain ⟨w, e, -⟩ := meets.wake rel
    exact ⟨w, e⟩

theorem MeetsRfc.answers_since {al : Bool} {ev : Option (Bl → Prop)}
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev) (l₀ : List E)
    (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    Answers m backUp (LayerSince Rel l₀ h₀) (fun _ => True) (evidenceOk ev) where
  refused := by
    rintro s h s' now - b x why okb ⟨l, rel⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (meets.arrive now b rel)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ea.symm.trans e)
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, l ++ es ++ es', by simpa [answer, List.append_assoc] using r''⟩
    · cases c
  pulled := by
    rintro s h s' now - x why ⟨l, rel⟩ ep hb
    obtain ⟨_, s₁, es, e, -, -, -, k⟩ := meets.pull now rel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ep.symm.trans e)
    obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
    exact ⟨s'', er, l ++ es ++ es', by simpa [List.append_assoc] using r''⟩

end Since

variable {p : PublicProfile}

/-- IP at its relation, tracking that every IP event appended after `m.ipLog` is quiet. -/
def PublicIpRel (m : PublicModel p) (ip : StackDriven.IpState p.R p.MB) (l : List IpNativeRoutedEv)
    (h : List IpEv) : Prop :=
  IpQuietFrom (IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog ip l h

/-- The same, where the log has sent no owed message since `m`. -/
abbrev PublicIpKept (m : PublicModel p) : StackDriven.IpState p.R p.MB → List IpNativeRoutedEv → List IpEv → Prop :=
  IpOwedSent (PublicIpRel m) (ipOwedOutputs m.ipLog)

/-- The UDP host `u` went on from `m.udp`, and `h` passed since. `next` is its history now,
`log` and `ends` are what was added. The rows may be in use or not. Each accepted datagram
keeps its number, and `owing` is the one whose report the native slot alone holds. -/
structure PublicUdpAt (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) (next : PublicSourceHistory) (log : PublicUdpLog)
    (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) (owing : Option Nat) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : ∃ ordinary, next.ordinary = m.udp.ordinary ++ ordinary
  logged : next.log = m.udp.log ++ log
  crossing : PublicUdpCrossing log h
  ledger : UdpLedger accepted (m.ended ++ ends) owing
  owing : UdpOrdinaryOwing u accepted next.refusal owing
  read : UdpEndsRead accepted ends h
  lookups : PublicSourceLookupsLogged next.entries next.lookups next.log.lookups
  state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
    m.base.udpRows u next.ordinary next.log.model q tagged next.entries next.lookups next.refusal
  aligned : PublicUdpOrdinalAlignment accepted next tagged

def PublicUdpOn (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) : Prop :=
  ∃ next log accepted ends owing q tagged, PublicUdpAt m u h next log accepted ends owing q tagged

/-- The public UDP calls are no part of a poll. -/
def publicUdpPollApi (p : PublicProfile) :
    Api (fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr) PublicUdpQuestion PublicUdpAnswer where
  admits := fun _ _ => False
  call := fun _ _ _ => fail .panic

/-- What the composition asks of IP: the admitted-clock laws it has. -/
def PublicIpSpec (p : PublicProfile) : Prop := ∀ m : PublicModel p,
  IpAdmittedClockSpec p.R p.MB (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
    RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp (PublicIpRel m)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true (some (linkSixNoticeMtuOk m.base.mtu))

/-- What the composition asks of UDP, for any reached table. Lanes 171 to 173, 181 and
185 have each native call; this puts them in the form the composition takes. -/
def PublicUdpLawfulSince (p : PublicProfile) : Prop := ∀ m : PublicModel p,
  Lawful (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (publicUdpPollApi p) Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) (PublicUdpOn m) (fun _ _ => True)
      (fun rq len => len = rq.payload.val) (fun _ => True) (fun _ _ => False)
      (evidenceOk (some Udp.Host.udpArrivalEvidence)) ∧
    Answers (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (fun _ _ => True)
      (PublicUdpOn m) (fun _ => True) (evidenceOk (some Udp.Host.udpArrivalEvidence)) ∧
    (∀ {u h} (now token : U64), PublicUdpOn m u h →
      ∃ u', (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.failed_v6 u now token =
        ok u' ∧ PublicUdpOn m u' (h ++ [.failed token.val])) ∧
    (∀ {u₀ u h₀ h now hd} (token : U64), PublicUdpOn m u₀ h₀ →
      (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare u₀ now =
        ok (some hd, u) → (∃ a, hd.requested.destination = .V6 a) → PublicUdpOn m u h →
      ∃ w d, (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.waiting_for_v6 u token =
          ok w ∧
        (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.deferred w now = ok d ∧
        PublicUdpOn m d (h ++ [.waiting token.val, .deferred (callTime now)])) ∧
    ∀ {u h}, PublicUdpOn m u h → PublicUdpOn m { u with too_big := none } h

/-- The four layers of the joined state `s`, from the model `m` where the step began,
with what passed between them since. No step that joins the transports calls IP's `prepare`, so IP is
the one with no packet of its own, and its log sends no owed message. `clock` is what the step has of IP's clock and
route cache, and of what passed at IP: the ceiling for an arrival or a lower step, the fresh cache for a turn. `H` is
what passed below Link and above TCP and UDP. -/
def PublicJoinedSince (m : PublicModel p) (T : U64) (clock : StackDriven.IpState p.R p.MB → List IpEv → Prop)
    (s : Joined p.R p.MB p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr)
    (H : List (StackEv (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) fictionet_interface_datagrams.IcmpMessage)
      layer.NoUnit layer.NoUnit fictionet_interface_streams.tcp.TcpError
      fictionet_interface_datagrams_with_ports.RecvError fictionet_interface_frames.Device
      fictionet_interface_frames.Device TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer
      PublicUdpQuestion PublicUdpAnswer fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ChainInv (networkStill p.R p.MB)
    (transportsTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst p.udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipStill p.R p.MB) (LayerSince (LinkNormalFrom m.base.link.Rel₁ m.linkLog) m.linkLog m.linkEvents)
        (fun ip h => LayerSince (PublicIpKept m) m.ipLog m.ipEvents ip h ∧ clock ip h)))
    (PairInv ipUpRouted
      (LayerTimed (TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst
        p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu) m.tcpRules T m.tcpLog m.tcpEvents)
      (PublicUdpOn m)) s H

#print axioms MeetsRfc.lawful_since
#print axioms MeetsRfc.answers_since

end StackGlue.Poll
