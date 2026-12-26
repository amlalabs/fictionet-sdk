import RfcFormTcpUniqPaws
import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.OurSynsWs
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # Timestamps in the host's reading are timestamps in every reading

When SYNs of one side differ in the Timestamps option, `AgreedOk` lets a reading choose. The host takes timestamps
only from the peer's first SYN (`TakesFirst`), and its own SYNs are alike (`OurSynsWs`), which leaves no choice once
the connection is established. -/

open TcpProtoSpec TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {net : Network} {cfg : LocalConfig} {a b : Agreed} {p : List Event}

/-- On a passive open whose SYNs, on both sides, have timestamps from the start, every agreement has them. A later
<SYN,ACK> of the peer may lack the option: the agreement is read right after this side's first SYN. -/
private theorem stamps_of_passive (events : ∀ pe ∈ withPrefix p, EventOk net cfg b pe) {x : Rx}
    (first : peerSyn p = some x) (stamped : x.seg.tsValues.isEmpty = false) (plain : crossingSyns p = false)
    {syn : Segment} (initial : peerInitialSyn p = some syn)
    (mine : (ourSyns p).any (fun o => !o.tsValues.isEmpty) = true)
    (alike : (ourSyns p).any (·.tsValues.isEmpty) = false) : b.tsOk = true := by
  obtain ⟨pre, t, post, rfl, none_, isSyn, has⟩ := split_at_own_stamped_syn p mine
  have sent := events (pre, .sent t) (TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid pre post _)
  have before : ∀ pe ∈ withPrefix pre, EventOk net cfg b pe := fun pe inside =>
    events pe (SendStream.withPrefix_append_mem inside)
  have unsent : ourSyns pre = [] := by
    rw [TcpLayerTopTsSynAckPrefix.ourSyns_append, List.any_append, Bool.or_eq_false_iff] at alike
    refine List.eq_nil_iff_forall_not_mem.mpr fun o inside => ?_
    exact List.any_eq_false.mp alike.1 o inside (by simpa using List.any_eq_false.mp none_ o inside)
  have ours : ourSyns (pre ++ [.sent t]) = [t.seg] := by rw [Handshake.ourSyns_sent, unsent, isSyn]; rfl
  have acks : t.seg.header.flags.ack = true := by
    by_contra bare
    obtain ⟨y, found, -⟩ := Option.map_eq_some_iff.mp initial
    have crossed : crossingSyns (pre ++ .sent t :: post) = true := (Bool.and_eq_true _ _).mpr
      ⟨List.any_eq_true.mpr ⟨t.seg, by rw [List.append_cons, TcpLayerTopTsSynAckPrefix.ourSyns_append, ours]; simp,
        by simp [Segment.isInitialSyn, show t.seg.header.flags.syn = true from isSyn, bare]⟩,
      List.any_eq_true.mpr ⟨y, List.mem_of_find?_eq_some found,
        List.find?_some (p := fun r : Rx => r.seg.isInitialSyn && r.d.action == .process) found⟩⟩
    rw [plain] at crossed; cases crossed
  obtain ⟨y, known⟩ := Option.isSome_iff_exists.mp (sent.sent_rules.2.2.2.2.2.1 isSyn acks).1
  obtain rfl : y = x := Option.some.inj ((peerSyn_append known _).symm.trans first)
  have theirs : peerSyns (pre ++ [.sent t]) = [y.seg] := by
    have single := TcpLayerTopRowEmitRecords.peerSyns_unsent before unsent
      (SendStream.noIss_inv pre before (SendStream.iss_none_of_ourSyns_nil pre unsent)).fin
    have head := TcpLayerPeerFirstSyn.peerSyns_head before known
    rw [TcpLayerTopCloseAbort.peerSyns_snoc_nonrx _ _ (by simp), single]
    rw [single] at head
    cases is : peerInitialSyn pre <;> rw [is] at head <;> simp_all
  have shaken : handshakeSeen (pre ++ [.sent t]) = true := by
    unfold handshakeSeen; rw [peerSyn_append known, ours]; rfl
  refine tsOk_of_stamped_syns sent.1 shaken (by rw [ours]; simp [has]) (fun crossed => ?_) fun _ => ?_
  · rw [List.append_cons] at plain
    rw [crossingSyns_front plain] at crossed; cases crossed
  · rw [theirs, ours]; simp [stamped, has]

/-- With timestamps in the host's own agreement `a`, any agreement `b` on the same events has them. -/
theorem stamps_in_every_reading {v w : IpVersion} {r s : Nat} (events : ∀ pe ∈ withPrefix p, EventOk net cfg b pe)
    (own : AgreedOk v r p a) (other : AgreedOk w s p b) (ours : OurSynsWs p) (values : TakesFirst a p)
    (open_ : established b p = true) (on : a.tsOk = true) : b.tsOk = true := by
  obtain ⟨known, acked⟩ := (Bool.and_eq_true _ _).mp open_
  obtain ⟨x, first⟩ := Option.isSome_iff_exists.mp known
  have stamped : x.seg.tsValues.isEmpty = false := by simpa using (values x first).2.2 on
  obtain ⟨rest, syns⟩ := List.head?_eq_some_iff.mp (TcpLayerPeerFirstSyn.peerSyns_head events first)
  have shaken : handshakeSeen p = true := by
    unfold handshakeSeen
    cases sent : ourSyns p with
    | nil => rw [sndState_synAcked_false_of_ourSyns_nil b p sent] at acked; cases acked
    | cons => rw [known]; rfl
  have mine : (ourSyns p).any (fun o => !o.tsValues.isEmpty) = true := by
    have fixed := (own.2 shaken).2
    cases crossing : crossingSyns p with
    | false =>
      simp only [crossing, on, Bool.true_eq_false, false_and, false_or, Bool.false_eq_true, ↓reduceIte] at fixed
      exact fixed.2.2
    | true =>
      by_contra bare
      have initial : (txs p).any (·.seg.isInitialSyn) = true := by
        obtain ⟨o, member, is⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp crossing).1
        obtain ⟨t, sent, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
        exact List.any_eq_true.mpr ⟨t, sent, is⟩
      have settled : crossingOptionsSettled p = true := by
        unfold crossingOptionsSettled crossingAckSeen
        rw [ourSynAcked_eq b p, acked, initial]; rfl
      simp [crossing, bare, settled, on] at fixed
  have alike : (ourSyns p).any (·.tsValues.isEmpty) = true → crossingSyns p = true := fun bare => by
    by_contra plain
    obtain ⟨o, among, has⟩ := List.any_eq_true.mp mine
    obtain ⟨o', among', lacks⟩ := List.any_eq_true.mp bare
    have same : o.tsValues.isEmpty = o'.tsValues.isEmpty := ours.2.2.1 (Bool.eq_false_iff.mpr plain) o among o' among'
    rw [same, lacks] at has
    cases has
  cases initial : peerInitialSyn p with
  | none =>
    refine tsOk_of_stamped_syns other shaken mine (fun crossed => ?_) fun plain => ⟨?_, ?_⟩
    · obtain ⟨_, is⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing crossed
      rw [initial] at is; cases is
    · rw [TcpLayerOldSyn.peerSyns_eq, initial] at syns ⊢
      cases answer : TcpLayerOldSyn.firstSynAck p <;> rw [answer] at syns <;> simp_all
    · exact Bool.eq_false_iff.mpr fun bare => by rw [alike bare] at plain; cases plain
  | some syn =>
    obtain rfl : syn = x.seg := by
      rw [TcpLayerOldSyn.peerSyns_eq, initial] at syns; simpa using congrArg List.head? syns
    cases crossing : crossingSyns p with
    | true =>
      refine tsOk_of_stamped_syns other shaken mine (fun _ => ?_) fun plain => by rw [crossing] at plain; cases plain
      obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp initial
      have is := List.find?_some (p := fun r : Rx => r.seg.isInitialSyn && r.d.action == .process) found
      rw [syns, List.any_cons, ← same, ((Bool.and_eq_true _ _).mp is).1, same, stamped]; rfl
    | false =>
      exact stamps_of_passive events first stamped crossing initial mine
        (Bool.eq_false_iff.mpr fun bare => by rw [alike bare] at crossing; cases crossing)

end TcpLayerLate
