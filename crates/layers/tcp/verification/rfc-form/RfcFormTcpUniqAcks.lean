import RfcFormTcpUniqProtoRel
import TcpProtoSpec.SendStream

/-! # `rcvShiftNow`, `sentAcks`, `receiveState`, `needsAck` and `acksRx` across `ProtoRel` -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Monotonicity of `handshakeSeen` / `windowScaleSeen` and `rcvShiftNow` uniqueness -/

theorem ourSyns_append (p q : List Event) : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  simp [ourSyns, txs, List.filterMap_append, List.filter_append]

theorem peerSyn_isSome_mono (p q : List Event) (h : (peerSyn p).isSome = true) :
    (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hf : (p.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rw [hf] at h; simp at h
  | some _ => simp

theorem handshakeSeen_mono (p q : List Event) (h : handshakeSeen p = true) :
    handshakeSeen (p ++ q) = true := by
  unfold handshakeSeen at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨peerSyn_isSome_mono p q h.1, ?_⟩
  rw [ourSyns_append]
  cases ho : ourSyns p with
  | nil => rw [ho] at h; simp at h
  | cons _ _ => rfl

theorem peerSyns_subset_append (p q : List Event) {s : Segment} (hs : s ∈ peerSyns p) :
    s ∈ peerSyns (p ++ q) := by
  unfold peerSyns at hs ⊢
  have h1 : ∀ (a b : Option Segment), s ∈ [a, b].filterMap id ↔ a = some s ∨ b = some s := by
    intro a b
    cases a <;> cases b <;> simp [eq_comm]
  rw [h1] at hs ⊢
  rcases hs with hsyn | hsa
  · left
    simp only [rxs, List.filterMap_append, List.find?_append]
    cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | none => rw [hf] at hsyn; cases hsyn
    | some r =>
      rw [hf] at hsyn
      have hf' : (p.filterMap Event.rx?).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some r := hf
      rw [hf']
      simpa using hsyn
  · right
    have hwp : ∀ (acc a b : List Event),
        withPrefixAux acc (a ++ b) = withPrefixAux acc a ++ withPrefixAux (acc ++ a) b := by
      intro acc a b
      induction a generalizing acc with
      | nil => simp [withPrefixAux]
      | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]
    unfold withPrefix at hsa ⊢
    rw [hwp [] p q, List.findSome?_append]
    let f : List Event × Event → Option Segment := fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none
    change (withPrefixAux [] p).findSome? f = some s at hsa
    change ((withPrefixAux [] p).findSome? f).or ((withPrefixAux ([] ++ p) q).findSome? f) = some s
    rw [hsa]; rfl

theorem windowScaleSeen_mono (p q : List Event) (h : windowScaleSeen p = true) :
    windowScaleSeen (p ++ q) = true := by
  unfold windowScaleSeen at h ⊢
  simp only [Bool.and_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨s1, hs1, hws1⟩, ⟨s2, hs2, hws2⟩⟩ := h
  exact ⟨⟨s1, by rw [ourSyns_append]; exact List.mem_append_left _ hs1, hws1⟩,
    ⟨s2, peerSyns_subset_append p q hs2, hws2⟩⟩

theorem agreedOk_of_validTraceUntimed_prefix {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) {k : Nat} (hk0 : 0 < k)
    (hkle : k ≤ tr.length) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted (tr.take k) a := by
  have hlt : k - 1 < tr.length := by omega
  rcases he : tr[k - 1]? with _ | e
  · exact absurd (List.getElem?_eq_none_iff.mp he) (by omega)
  · have hmem := mem_withPrefix_of_getElem? tr he
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (tr.take (k - 1), e) hmem
    have htk : tr.take (k - 1) ++ [e] = tr.take k := by
      have h1 := withPrefix_take_snoc tr he
      have h2 : k - 1 + 1 = k := by omega
      rw [h2] at h1
      exact h1.symm
    rw [← htk]
    exact hev.1

/-- Before our first SYN no SYN,ACK of the peer is processed: with nothing sent, no ACK is
acceptable (RFC 9293 section 3.10.7.4 fifth check). -/
theorem synAck_not_processed_before_syn {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (hall : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (hev : EventOk net cfg a (p, .received x)) (hours : ourSyns p = [])
    (hsa : x.seg.isSynAck = true) : x.d.action ≠ .process := by
  intro hproc
  have hn : SendStream.NoIss a p :=
    SendStream.noIss_inv p hall (SendStream.iss_none_of_ourSyns_nil p hours)
  have hst : (sndState a p).una = (sndState a p).nxt := by
    have h : ∀ q, ourSyns q = [] → (sndState a q).una = (sndState a q).nxt := by
      refine SendStream.snoc_induct (fun _ => rfl) ?_
      intro q e ih hq
      rw [ourSyns_append] at hq
      obtain ⟨hq1, hq2⟩ := List.append_eq_nil_iff.mp hq
      have hi := SendStream.iss_none_of_ourSyns_nil (a := a) q hq1
      have ih := ih hq1
      rw [ZeroWindow.sndState_append]
      unfold sndStep
      cases e with
      | sent t =>
        have hns : t.seg.isSyn = false := by
          cases h : t.seg.isSyn with
          | false => rfl
          | true => simp [ourSyns, txs, Event.tx?, h] at hq2
        simp [hi, hns, ih]
      | received r => simp [hi, ih]
      | _ => exact ih
    exact h p hours
  have hfl : x.seg.header.flags.syn = true ∧ x.seg.header.flags.ack = true := by
    simpa [Segment.isSynAck] using hsa
  have hini : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hfl.2]
  have hact := (EventOk.recv_ok hev).action
  split at hact
  · rw [hproc] at hact; cases hact
  have hno : ¬(lt32 (sndState a p).una x.seg.header.ack = true ∧
      le32 x.seg.header.ack (sndState a p).nxt = true) := by
    rw [hst]
    intro ⟨h1, h2⟩
    rw [SendStream.lt32_of_le32 h2] at h1; cases h1
  have hfin : (peerSyn p).isSome = true → phase a p = .synReceived := by
    intro h; simp [phase, established, hn.synAcked, hn.fin, h]
  have hsynced : ¬ SyncedActionOk cfg a p x .process ∨ peerSyn p = none := by
    cases hps : peerSyn p with
    | none => exact .inr rfl
    | some ps =>
      left
      have hph := hfin (by rw [hps]; rfl)
      intro h
      dsimp only [SyncedActionOk] at h
      split at h
      · split at h
        · split at h
          · rcases h with h | ⟨_, _, h⟩ <;> cases h
          · cases h
        · split at h <;> cases h
      · split at h
        · rcases h with h | ⟨_, _, h⟩ <;> cases h
        · split at h
          · split at h <;> cases h
          · split at h
            · split at h <;> cases h
            · split at h
              · cases h
              · have hb : ackAction cfg.rfc5961Ack (phase a p == .synReceived)
                    (ackCheckUna cfg a p) (sndState a p).nxt (ackReach cfg a p)
                    x.seg.header.ack ≠ .process := by
                  unfold ackAction ackCheckUna
                  split
                  · intro h; cases h
                  · have received : (Phase.synReceived == Phase.synchronized) = false := rfl
                    simp only [hph, beq_self_eq_true, received, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hno]
                    intro h; cases h
                split at h
                · cases h
                · exact hb h.symm
  unfold ActionOk at hact
  dsimp only at hact
  split at hact
  · rw [hproc] at hact; cases hact
  cases hps : peerSyn p with
  | none =>
    have hph : phase a p = .start := by
      simp [phase, established, hps, hours]
    rw [hph] at hact
    simp only [hfl.2, ↓reduceIte] at hact
    rw [hproc] at hact
    split at hact <;> cases hact
  | some ps =>
    have hns : ¬ SyncedActionOk cfg a p x .process := by
      rcases hsynced with h | h
      · exact h
      · rw [hps] at h; cases h
    rw [hfin (by rw [hps]; rfl)] at hact
    dsimp only at hact
    rw [hproc] at hact
    rcases hact with ⟨_, h, _⟩ | hact
    · rw [hini] at h; cases h
    split at hact
    · split at hact <;> cases hact
    split at hact
    · cases hact
    split at hact
    · exact hns hact
    split at hact
    · exact hns hact
    split at hact
    · exact hns hact
    rcases hact with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩
    · split at h
      · cases h
      · split at h <;> cases h
    · rcases h with h | ⟨_, _, h⟩ <;> cases h
    · exact hns h

/-- Before our first SYN the peer's handshake SYNs are its initial SYN alone. -/
theorem peerSyns_before_syn {net : Network} {cfg : LocalConfig} {a : Agreed} :
    ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → ourSyns p = [] →
      peerSyns p = (peerInitialSyn p).toList := by
  have hnone : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
      ourSyns p = [] → (withPrefix p).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r)
          then some r.seg else none
        | _ => none) = none := by
    refine SendStream.snoc_induct (fun _ _ => rfl) ?_
    intro q e ih hall hq
    obtain ⟨hpre, hev⟩ := SendStream.allOk_snoc hall
    rw [ourSyns_append] at hq
    have hq1 := (List.append_eq_nil_iff.mp hq).1
    rw [Progress.withPrefix_append, List.findSome?_append, ih hpre hq1]
    cases e with
    | received r =>
      cases hsa : r.seg.isSynAck with
      | false => simp [hsa]
      | true =>
        have h1 := synAck_not_processed_before_syn hpre hev hq1 hsa
        have h2 : crossingSynAck q r = false := by
          apply crossingSynAck_false_of_tests
          have hf : (txs q).find? (·.seg.isInitialSyn) = none := by
            rw [List.find?_eq_none]
            intro t ht hi
            have : t.seg ∈ ourSyns q := by
              refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
              simp only [Segment.isInitialSyn, Bool.and_eq_true] at hi
              simpa [Segment.isSyn] using hi.1
            rw [hq1] at this; cases this
          simp [crossingSynAckTests, hf]
        simp [h1, h2]
    | _ => simp
  intro p hall hq
  refine (congrArg (fun o => [((rxs p).find? (fun r =>
    r.seg.isInitialSyn && r.d.action == .process)).map (·.seg), o].filterMap id)
    (hnone p hall hq)).trans ?_
  unfold peerInitialSyn
  cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;> rfl

/-- Our first SYN, with the log before it. -/
theorem first_syn_split : ∀ p : List Event, ourSyns p ≠ [] →
    ∃ l x r, p = l ++ Event.sent x :: r ∧ ourSyns l = [] ∧ x.seg.isSyn = true := by
  intro p
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons e p ih =>
    intro h
    by_cases he : ourSyns [e] = []
    · have hp : ourSyns p ≠ [] := by
        intro hp; apply h
        rw [show e :: p = [e] ++ p from rfl, ourSyns_append, he, hp]; rfl
      obtain ⟨l, x, r, rfl, hl, hx⟩ := ih hp
      refine ⟨e :: l, x, r, rfl, ?_, hx⟩
      rw [show e :: l = [e] ++ l from rfl, ourSyns_append, he, hl]; rfl
    · cases e with
      | sent x =>
        refine ⟨[], x, p, rfl, rfl, ?_⟩
        cases hx : x.seg.isSyn with
        | true => rfl
        | false => exact absurd (by simp [ourSyns, txs, Event.tx?, hx]) he
      | _ => exact absurd rfl he

/-- The agreement when every handshake SYN of both sides has Window Scale and none cross. -/
theorem agreedOk_rcvShift_offered {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (h : AgreedOk v r p a) (hhs : handshakeSeen p = true) (hcs : crossingSyns p = false)
    (hours : ∀ s ∈ ourSyns p, s.wsValues.isEmpty = false)
    (htheirs : ∀ s ∈ peerSyns p, s.wsValues.isEmpty = false) : a.rcvShift = r := by
  have ha := (h.2 hhs).1
  have ho : (ourSyns p).any (·.wsValues.isEmpty) = false := by
    rw [List.any_eq_false]; intro s hs; rw [hours s hs]; exact Bool.false_ne_true
  have ht : (peerSyns p).any (·.wsValues.isEmpty) = false := by
    rw [List.any_eq_false]; intro s hs; rw [htheirs s hs]; exact Bool.false_ne_true
  rw [hcs] at ha
  simp only [Bool.false_eq_true, ↓reduceIte, ho, ht, or_self, and_false, false_or] at ha
  exact ha.1

/-- Without crossing SYNs the count our window fields are shifted by is the one we offered, once
both sides sent Window Scale. It is fixed when our first SYN goes: the peer's initial SYN has the
option then, and a later SYN,ACK of the peer without it changes nothing. -/
theorem rcvShift_eq_wanted {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr p q : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) (hp : tr = p ++ q)
    (hws : SynsWsConsistent p) (hcs : crossingSyns p = false)
    (hhs : handshakeSeen p = true) (hseen : windowScaleSeen p = true) :
    a.rcvShift = (cfgOf secret).rcvShiftWanted := by
  subst hp
  have hall : ∀ pe ∈ withPrefix (p ++ q), EventOk net (cfgOf secret) a pe :=
    hv.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hso, hsp⟩ := (Bool.and_eq_true _ _).mp hseen
  obtain ⟨so, hso, hne⟩ := List.any_eq_true.mp hso
  have hours : ∀ s ∈ ourSyns p, s.wsValues.isEmpty = false := by
    intro s hs; rw [hws hcs s hs so hso]; simpa using hne
  have hsome : ourSyns p ≠ [] := List.ne_nil_of_mem hso
  obtain ⟨l, x, r, rfl, hl, hx⟩ := first_syn_split p hsome
  have hxm : x.seg ∈ ourSyns (l ++ Event.sent x :: r) := by
    rw [ourSyns_append]
    refine List.mem_append_right _ ?_
    simp [ourSyns, txs, Event.tx?, hx]
  have hev : EventOk net (cfgOf secret) a (l, .sent x) := by
    refine hall _ ?_
    rw [List.append_assoc]
    unfold withPrefix
    rw [Progress.withPrefixAux_append_list]
    exact List.mem_append_right _ (by simp [withPrefixAux])
  have hpre : ∀ pe ∈ withPrefix l, EventOk net (cfgOf secret) a pe := by
    intro pe hpe
    refine hall pe ?_
    rw [List.append_assoc]
    exact SendStream.withPrefix_append_mem hpe
  cases hack : x.seg.header.flags.ack with
  | true =>
    -- Our SYN,ACK: the peer's initial SYN is in the log before it, with Window Scale.
    have hoff : peerInitialSynHas l (fun o => !o.wsValues.isEmpty) = true := by
      obtain ⟨-, -, -, -, -, -, -, -, hrw, -⟩ := hev.sent_rules
      have hxe := hours x.seg hxm
      cases hw : x.seg.wsValues with
      | nil => rw [hw] at hxe; cases hxe
      | cons c cs => exact (hrw c (by rw [hw]; exact List.mem_cons_self ..)).2.1 hack
    have hpe : ∃ ps, peerInitialSyn l = some ps ∧ ps.wsValues.isEmpty = false := by
      unfold peerInitialSynHas at hoff
      cases h : peerInitialSyn l with
      | none => rw [h] at hoff; cases hoff
      | some ps => rw [h] at hoff; exact ⟨ps, rfl, by simpa using hoff⟩
    obtain ⟨ps, hps, hpw⟩ := hpe
    have hpeer : peerSyns (l ++ [Event.sent x]) = [ps] := by
      have h : peerSyns (l ++ [Event.sent x]) = peerSyns l := by
        simp [peerSyns, rxs, Event.rx?, Progress.withPrefix_append, List.findSome?_append]
      rw [h, peerSyns_before_syn l hpre hl, hps]; rfl
    have hour : ourSyns (l ++ [Event.sent x]) = [x.seg] := by
      rw [ourSyns_append, hl]; simp [ourSyns, txs, Event.tx?, hx]
    have hhs1 : handshakeSeen (l ++ [Event.sent x]) = true := by
      have hp : (peerSyn l).isSome = true := by
        unfold peerInitialSyn at hps
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hps
        have hym := List.mem_of_find?_eq_some hy
        have hyp := List.find?_some hy
        unfold peerSyn
        rw [List.find?_isSome]
        refine ⟨y, hym, ?_⟩
        simp only [Segment.isInitialSyn, Segment.isSyn, Bool.and_eq_true] at hyp ⊢
        exact ⟨hyp.1.1, hyp.2⟩
      unfold handshakeSeen
      rw [peerSyn_isSome_mono l _ hp, hour]; rfl
    have hcs1 : crossingSyns (l ++ [Event.sent x]) = false := by
      unfold crossingSyns
      rw [hour]
      simp [Segment.isInitialSyn, hack]
    exact agreedOk_rcvShift_offered hev.1 hhs1 hcs1
      (by rw [hour]; intro s hs; rw [List.mem_singleton.mp hs]; exact hours _ hxm)
      (by rw [hpeer]; intro s hs; rw [List.mem_singleton.mp hs]; exact hpw)
  | false =>
    -- Our initial SYN: no initial SYN of the peer is processed, or the SYNs cross.
    have hini : x.seg.isInitialSyn = true := by
      simpa [Segment.isInitialSyn, hack, Segment.isSyn] using hx
    have hno : (rxs (l ++ Event.sent x :: r)).any
        (fun r => r.seg.isInitialSyn && r.d.action == .process) = false := by
      unfold crossingSyns at hcs
      rwa [List.any_eq_true.mpr ⟨x.seg, hxm, hini⟩, Bool.true_and] at hcs
    have hag := agreedOk_of_validTraceUntimed_prefix hv
      (k := (l ++ Event.sent x :: r).length) (by simp) (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hag
    refine agreedOk_rcvShift_offered hag hhs hcs hours ?_
    have hf : (rxs (l ++ Event.sent x :: r)).find?
        (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
      rw [List.find?_eq_none]; exact List.any_eq_false.mp hno
    obtain ⟨sp, hsp, hnp⟩ := List.any_eq_true.mp hsp
    intro s hs
    unfold peerSyns at hs hsp
    rw [hf] at hs hsp
    generalize (withPrefix (l ++ Event.sent x :: r)).findSome? _ = o at hs hsp
    cases o with
    | none => simp at hs
    | some o =>
      simp at hs hsp
      rw [hs, ← hsp]; simpa using hnp

/-- With crossing SYNs the count our window fields are shifted by is fixed by the peer's initial
SYN, which `ProtoRel` keeps. -/
theorem agreedOk_rcvShift_eq {v₁ v₂ : IpVersion} {r : Nat} {p₁ p₂ : List Event} {a₁ a₂ : Agreed}
    (h1 : AgreedOk v₁ r p₁ a₁) (h2 : AgreedOk v₂ r p₂ a₂)
    (hrel : ProtoRel p₁ p₂) (hcs : crossingSyns p₁ = true)
    (hhs : handshakeSeen p₁ = true) (hwsSeen : windowScaleSeen p₁ = true) :
    a₁.rcvShift = a₂.rcvShift := by
  have ha1 := (h1.2 hhs).1
  have ha2 := (h2.2 ((handshakeSeen_protoRel hrel).symm.trans hhs)).1
  rw [hcs, hwsSeen] at ha1
  rw [← crossingSyns_protoRel hrel, hcs, ← windowScaleSeen_protoRel hrel, hwsSeen,
    ← peerSyns_protoRel hrel] at ha2
  simp only [↓reduceIte] at ha1 ha2
  split at ha1
  · rename_i hi
    simp only [hi, ↓reduceIte] at ha2
    exact ha1.1.trans ha2.1.symm
  · rename_i hi
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at ha2
    exact ha1.1.trans ha2.1.symm

theorem rcvShiftNow_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁)
    {k : Nat} (hk : k ≤ p₁.length) :
    rcvShiftNow a₁ (p₁.take k) = rcvShiftNow a₂ ((p₂ ++ ext_p).take k) := by
  have hlen : p₁.length = p₂.length := hrel.length
  rw [List.take_append_of_le_length (by omega)]
  have hrelk : ProtoRel (p₁.take k) (p₂.take k) := hrel.take k
  unfold rcvShiftNow
  rw [handshakeSeen_protoRel hrelk, windowScaleSeen_protoRel hrelk]
  cases hcond : (handshakeSeen (p₂.take k) && windowScaleSeen (p₂.take k)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true] at hcond
    have hhs_k : handshakeSeen (p₁.take k) = true := by
      rw [handshakeSeen_protoRel hrelk]; exact hcond.1
    have hws_k : windowScaleSeen (p₁.take k) = true := by
      rw [windowScaleSeen_protoRel hrelk]; exact hcond.2
    have hk0 : 0 < k := by
      cases k with
      | zero => simp [handshakeSeen, peerSyn, rxs] at hhs_k
      | succ _ => exact Nat.succ_pos _
    have hsplit : p₁ = p₁.take k ++ p₁.drop k := (List.take_append_drop k p₁).symm
    have hhs_full : handshakeSeen p₁ = true := by
      rw [hsplit]; exact handshakeSeen_mono _ _ hhs_k
    have hws_full : windowScaleSeen p₁ = true := by
      rw [hsplit]; exact windowScaleSeen_mono _ _ hws_k
    have hag1 : AgreedOk net₁.version (cfgOf secret).rcvShiftWanted p₁ a₁ := by
      have := agreedOk_of_validTraceUntimed_prefix hv1 (k := p₁.length) (by omega) (Nat.le_refl _)
      rwa [List.take_length] at this
    have hag2 : AgreedOk net₂.version (cfgOf secret).rcvShiftWanted p₂ a₂ := by
      have := agreedOk_of_validTraceUntimed_prefix hv2 (k := p₂.length) (by omega) (by simp)
      rwa [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at this
    have hr : a₁.rcvShift = a₂.rcvShift := by
      cases hcs : crossingSyns p₁ with
      | true => exact agreedOk_rcvShift_eq hag1 hag2 hrel hcs hhs_full hws_full
      | false =>
        have hws2 : SynsWsConsistent p₂ := by
          intro _; rw [← ourSyns_protoRel hrel]; exact hws hcs
        exact (rcvShift_eq_wanted (q := []) hv1 (List.append_nil _).symm hws hcs hhs_full
          hws_full).trans (rcvShift_eq_wanted hv2 rfl hws2
            ((crossingSyns_protoRel hrel).symm.trans hcs)
            ((handshakeSeen_protoRel hrel).symm.trans hhs_full)
            ((windowScaleSeen_protoRel hrel).symm.trans hws_full)).symm
    simp [hr]

/-! ## `sentAcks`, `receiveState`, `needsAck`, and `acksRx` agreement -/

theorem sentAcks_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentAcks a (p ++ [e]) =
      match e with
      | .sent t =>
        if t.seg.header.flags.ack && !t.seg.header.flags.rst then
          (sentAcks a p).filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
            if t.seg.isSyn then t.seg.header.window.toNat
            else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
        else sentAcks a p
      | .received r =>
        if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
        else sentAcks a p
      | _ => sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem sentAcks_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁) :
    ∀ k, k ≤ p₁.length → sentAcks a₁ (p₁.take k) = sentAcks a₂ ((p₂ ++ ext_p).take k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlen : p₁.length = p₂.length := hrel.length
    have hkl : k < p₁.length := by omega
    have hih := ih (by omega)
    rw [List.take_append_of_le_length (by omega)] at hih ⊢
    rcases he1 : p₁[k]? with _ | e1
    · exact absurd (List.getElem?_eq_none_iff.mp he1) (by omega)
    · rcases he2 : p₂[k]? with _ | e2
      · exact absurd (List.getElem?_eq_none_iff.mp he2) (by omega)
      · rw [withPrefix_take_snoc p₁ he1, withPrefix_take_snoc p₂ he2, sentAcks_snoc, sentAcks_snoc]
        by_cases hk0 : k = 0
        · subst hk0
          rcases hrel with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩
          · rw [he1] at he2; cases he2
            have hr := rcvShiftNow_eq hv1 hv2 (ProtoRel.refl _) hws (Nat.zero_le _)
            simp only [List.take_zero] at hr ⊢
            cases e1 with
            | sent t => simp [sentAcks, withPrefix, withPrefixAux, hr]
            | _ => rfl
          · simp at he1 he2; subst he1; subst he2
            simp [peerSyn, rxs, sentAcks, withPrefix, withPrefixAux]
        · have heeq : e1 = e2 := by
            have := hrel.getElem?_pos (i := k) (by omega)
            rw [he1, he2] at this
            exact Option.some.inj this
          subst heeq
          have hr := rcvShiftNow_eq hv1 hv2 hrel hws (k := k) (by omega)
          rw [List.take_append_of_le_length (by omega)] at hr
          have hps := peerSyn_isSome_protoRel (hrel.take k)
          cases e1 with
          | sent t => simp [hih, hr]
          | received r => simp [hih, hps]
          | _ => exact hih

theorem receiveState_snoc (a : Agreed) (p : List Event) (e : Event) :
    receiveState a (p ++ [e]) = receiveStep a (receiveState a p) (p, e) := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem receivePositions_congr {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (r : Rx)
    (hps : (peerSyn p₁).isSome = (peerSyn p₂).isSome)
    (hos : ourSyns p₁ = ourSyns p₂)
    (hsa : sentAcks a₁ p₁ = sentAcks a₂ p₂) :
    receivePositions a₁ p₁ r = receivePositions a₂ p₂ r := by
  unfold receivePositions
  have hnone : (peerSyn p₁).isNone = (peerSyn p₂).isNone := by
    cases h1 : peerSyn p₁ <;> cases h2 : peerSyn p₂ <;> simp_all
  rw [hnone, hos, hsa]

/-- Either `receiveState` agrees identically at prefix `k`, OR we are in the
pre-first-send state right after a clean reopened SYN (where `txs = []`,
`established = false`, `q₁.queued = []`, and `q₁.fin = none = q₂.fin`). -/
def RecvStateRel (a₁ a₂ : Agreed) (p₁ p₂ : List Event) : Prop :=
  receiveState a₁ p₁ = receiveState a₂ p₂ ∨
  (txs p₁ = [] ∧
   ∃ q₁ q₂, receiveState a₁ p₁ = some q₁ ∧ receiveState a₂ p₂ = some q₂ ∧
     q₁.next = q₂.next ∧ q₁.queued = [] ∧ q₁.fin = none ∧ q₁.finDone = false ∧
     q₂.fin = none ∧ q₂.finDone = false)

theorem sndState_synAcked_of_txs_nil (a : Agreed) (p : List Event) (h : txs p = []) :
    (sndState a p).iss = none ∧ (sndState a p).synAcked = false := by
  have hgen : ∀ (s : SndState) (acc xs : List Event),
      s.iss = none → s.synAcked = false → txs xs = [] →
      ((withPrefixAux acc xs).foldl (sndStep a) s).iss = none ∧
      ((withPrefixAux acc xs).foldl (sndStep a) s).synAcked = false := by
    intro s acc xs
    induction xs generalizing s acc with
    | nil => intro h1 h2 _; exact ⟨h1, h2⟩
    | cons x rest ih =>
      intro h1 h2 htx
      cases x with
      | sent t => simp [txs, Event.tx?] at htx
      | received r =>
        simp only [withPrefixAux, List.foldl_cons, sndStep, h1, Option.isSome_none,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih s (acc ++ [.received r]) h1 h2 (by simpa [txs, Event.tx?] using htx)
      | _ =>
        simp only [withPrefixAux, List.foldl_cons, sndStep]
        exact ih s (acc ++ [_]) h1 h2 (by simpa [txs, Event.tx?] using htx)
  exact hgen SndState.init [] p rfl rfl h

theorem established_false_of_txs_nil (a : Agreed) (p : List Event) (h : txs p = []) :
    established a p = false := by
  unfold established
  rw [(sndState_synAcked_of_txs_nil a p h).2, Bool.and_false]

theorem ourFinSeq_isSome_false_of_txs_nil (p : List Event) (h : txs p = []) :
    (ourFinSeq p).isSome = false := by
  unfold ourFinSeq; rw [h]; rfl

theorem receiveState_rel {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁) :
    ∀ k, k ≤ p₁.length → RecvStateRel a₁ a₂ (p₁.take k) ((p₂ ++ ext_p).take k) := by
  intro k
  induction k with
  | zero => intro _; exact Or.inl rfl
  | succ k ih =>
    intro hk
    have hlen : p₁.length = p₂.length := hrel.length
    have hih := ih (by omega)
    rw [List.take_append_of_le_length (by omega)] at hih ⊢
    rcases he1 : p₁[k]? with _ | e1
    · exact absurd (List.getElem?_eq_none_iff.mp he1) (by omega)
    · rcases he2 : p₂[k]? with _ | e2
      · exact absurd (List.getElem?_eq_none_iff.mp he2) (by omega)
      · rw [withPrefix_take_snoc p₁ he1, withPrefix_take_snoc p₂ he2]
        by_cases hk0 : k = 0
        · subst hk0
          rcases hrel with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, hq1, hf1, hsyn1⟩
          · rw [he1] at he2; cases he2
            left
            simp only [List.take_zero, List.nil_append]
            rw [show [e1] = [] ++ [e1] from rfl, receiveState_snoc, receiveState_snoc]
            have hsa := sentAcks_eq hv1 hv2 (ProtoRel.refl _) hws 0 (Nat.zero_le _)
            have hest := established_eq a₁ a₂ (ProtoRel.refl [e1])
            cases e1 with
            | received r =>
              have hrc1 : receiveState a₁ [] = none := rfl
              have hrc2 : receiveState a₂ [] = none := rfl
              simp only [receiveStep, receiveArrival, List.nil_append, hrc1, hrc2]
              rw [receivePositions_congr r rfl rfl (by simpa using hsa), hest]
            | _ => rfl
          · simp at he1 he2; subst he1; subst he2
            have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
            have hf2 : y₂.seg.header.flags.fin = false := by rw [← hseg]; exact hf1
            have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn1
            have hv_acc : ∀ (net : Network) (a : Agreed) (y : Rx) (tl : List Event),
                ValidTraceUntimed cfgOf secret net tolPpm a (.received y :: tl) →
                y.seg.isSyn = true → y.d.action = .process → y.taken = true := by
              intro net a y tl hv hsy hact
              have hev := hv.2.2.2.2.2.2.2.2.2.2 ([], .received y) (by simp [withPrefix, withPrefixAux])
              have hvo := hev.2.2.2.2.2.2.2.2.2.1
              have hmiss : missingTs a [] y = false := by
                simp [missingTs, synced, phase, established, peerSyn, rxs, ourSyns, txs, ourFinSeq]
              rcases hvo with h1 | ⟨_, hm⟩
              · have hacc : y.d.verdict = .accept := by
                  simpa [rxEffect, peerSyn, rxs, hsy, hact] using h1
                simp [Rx.taken, hacc, hact]
              · rw [hmiss] at hm; cases hm
            have ht1 : y₁.taken = true := hv_acc net₁ a₁ y₁ tail hv1 hsyn1 ha1
            have ht2 : y₂.taken = true := hv_acc net₂ a₂ y₂ (tail ++ ext_p) hv2 hsyn2 ha2
            have he1' : established a₁ [.received y₁] = false :=
              established_false_of_txs_nil a₁ _ rfl
            have he2' : established a₂ [.received y₂] = false :=
              established_false_of_txs_nil a₂ _ rfl
            right
            refine ⟨rfl,
              { next := y₁.seg.header.seq + 1, queued := [], fin := none, finDone := false },
              { next := y₂.seg.header.seq + 1, queued := y₂.d.queued, fin := none, finDone := false },
              ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
            · simp [receiveStep, receiveArrival, ht1, hf1, he1', hq1, receiveState, withPrefix,
                withPrefixAux, ourFinSeq_isSome_false_of_txs_nil [] rfl]
            · simp [receiveStep, receiveArrival, ht2, hf2, he2', receiveState, withPrefix,
                withPrefixAux, ourFinSeq_isSome_false_of_txs_nil [] rfl]
            · simp [hseg]
        · have heeq : e1 = e2 := by
            have := hrel.getElem?_pos (i := k) (by omega)
            rw [he1, he2] at this
            exact Option.some.inj this
          subst heeq
          have hrelk : ProtoRel (p₁.take k) (p₂.take k) := hrel.take k
          have hsa := sentAcks_eq hv1 hv2 hrel hws k (by omega)
          rw [List.take_append_of_le_length (by omega)] at hsa
          have hps := peerSyn_isSome_protoRel hrelk
          have hest := established_eq a₁ a₂ (hrelk.append [e1])
          rcases hih with heq | ⟨htx, q₁, q₂, hq1, hq2, hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩
          · left
            rw [receiveState_snoc, receiveState_snoc, heq]
            cases e1 with
            | received r =>
              simp only [receiveStep, receiveArrival]
              rw [receivePositions_congr r hps (ourSyns_protoRel hrelk) hsa, hest, hps,
                ourFinSeq_protoRel hrelk]
            | _ => rfl
          · cases e1 with
            | sent t =>
              -- `SendRules` on `p₁` at `k` forces `t.loc.held y = false` for all `y`
              have hmem := mem_withPrefix_of_getElem? p₁ he1
              have hev := hv1.event_ok hmem
              have hheld : ∀ y, t.loc.held y = false := by
                intro y
                cases hb : t.loc.held y with
                | false => rfl
                | true =>
                  have hsr := hev.sent_held_queued hb
                  obtain ⟨q, hq, hy, -⟩ := hsr
                  rw [hq1] at hq; cases hq
                  rw [hqq1] at hy; cases hy
              left
              rw [receiveState_snoc, receiveState_snoc]
              simp only [receiveStep, hq1, hq2, Option.map_some, hfin1, hfin2, hqq1]
              have hfilt : q₂.queued.filter (fun y => t.loc.held y || (none : Option UInt32) == some y) = [] := by
                simp [hheld]
              rw [hfilt]
              cases q₁; cases q₂
              simp only at hnext hqq1 hfin1 hfd1 hfin2 hfd2
              subst hnext; subst hqq1; subst hfin1; subst hfd1; subst hfin2; subst hfd2
              rfl
            | received r =>
              have htx' : txs (p₁.take k ++ [.received r]) = [] := by
                unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl
              have he1' : established a₁ (p₁.take k ++ [.received r]) = false :=
                established_false_of_txs_nil a₁ _ htx'
              have he2' : established a₂ (p₂.take k ++ [.received r]) = false := by
                rw [← hest]; exact he1'
              have hof1 : (ourFinSeq (p₁.take k)).isSome = false :=
                ourFinSeq_isSome_false_of_txs_nil _ htx
              have hof2 : (ourFinSeq (p₂.take k)).isSome = false := by
                rw [← ourFinSeq_protoRel hrelk]; exact hof1
              left
              rw [receiveState_snoc, receiveState_snoc]
              simp only [receiveStep, receiveArrival, hq1, hq2, hfd1, hfd2, hfin1, hfin2, hnext,
                he1', he2', hof1, hof2, Bool.and_false, Bool.or_false,
                receivePositions_congr r hps (ourSyns_protoRel hrelk) hsa, Option.getD_some,
                Bool.false_eq_true, ↓reduceIte, Option.map_some]
              cases ht : r.taken <;> simp [hnext, hfin1, hfin2, hfd1, hfd2]
            | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
            | closeRequested _ | closed _ _ =>
              right
              exact ⟨by unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl, q₁, q₂,
                by rw [receiveState_snoc]; simp [receiveStep, hq1],
                by rw [receiveState_snoc]; simp [receiveStep, hq2],
                hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩

theorem needsAck_and_acksRx_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁)
    {i : Nat} {r : Rx} (hi : p₁[i]? = some (.received r)) :
    (i = 0 → needsAck a₁ (p₁.take i) r = false ∧
      ∀ r2, (p₂ ++ ext_p)[i]? = some (.received r2) → needsAck a₂ ((p₂ ++ ext_p).take i) r2 = false) ∧
    (0 < i → (p₂ ++ ext_p)[i]? = some (.received r) ∧
      needsAck a₁ (p₁.take i) r = needsAck a₂ ((p₂ ++ ext_p).take i) r ∧
      (needsAck a₁ (p₁.take i) r = true →
        ∀ tx, acksRx a₁ (p₁.take i) r tx = acksRx a₂ ((p₂ ++ ext_p).take i) r tx)) := by
  have hilt : i < p₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlen : p₁.length = p₂.length := hrel.length
  constructor
  · intro hi0
    subst hi0
    refine ⟨?_, ?_⟩
    · have hest : established a₁ [.received r] = false := established_false_of_txs_nil a₁ _ rfl
      simp only [List.take_zero, needsAck, receiveState, withPrefix, withPrefixAux, List.foldl_nil,
        receiveArrival, List.nil_append, hest, ourFinSeq_isSome_false_of_txs_nil [] rfl,
        Bool.and_false, Bool.or_false]
      cases ht : r.taken <;> simp [lt32_irrefl]
    · intro r2 _
      have hest : established a₂ [.received r2] = false := established_false_of_txs_nil a₂ _ rfl
      simp only [List.take_zero, needsAck, receiveState, withPrefix, withPrefixAux, List.foldl_nil,
        receiveArrival, List.nil_append, hest, ourFinSeq_isSome_false_of_txs_nil [] rfl,
        Bool.and_false, Bool.or_false]
      cases ht : r2.taken <;> simp [lt32_irrefl]
  · intro hipos
    have hi2 : (p₂ ++ ext_p)[i]? = some (.received r) := by
      rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos hipos, hi]
    refine ⟨hi2, ?_⟩
    have hst := receiveState_rel hv1 hv2 hrel hws i (by omega)
    rw [List.take_append_of_le_length (by omega)] at hst ⊢
    have hrel_i : ProtoRel (p₁.take i) (p₂.take i) := hrel.take i
    have hsa := sentAcks_eq hv1 hv2 hrel hws i (by omega)
    rw [List.take_append_of_le_length (by omega)] at hsa
    have hps := peerSyn_isSome_protoRel hrel_i
    have hest := established_eq a₁ a₂ (hrel_i.append [.received r])
    rcases hst with heq | ⟨htx, q₁, q₂, hq1, hq2, hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩
    · have harr : receiveArrival a₁ (p₁.take i) (receiveState a₁ (p₁.take i)) r =
          receiveArrival a₂ (p₂.take i) (receiveState a₂ (p₂.take i)) r := by
        rw [heq]
        unfold receiveArrival
        rw [receivePositions_congr r hps (ourSyns_protoRel hrel_i) hsa, hest, hps,
          ourFinSeq_protoRel hrel_i]
      refine ⟨?_, fun _ tx => ?_⟩
      · unfold needsAck; rw [harr, heq]
      · unfold acksRx; rw [harr]
    · have htx' : txs (p₁.take i ++ [.received r]) = [] := by
        unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl
      have he1' : established a₁ (p₁.take i ++ [.received r]) = false :=
        established_false_of_txs_nil a₁ _ htx'
      have he2' : established a₂ (p₂.take i ++ [.received r]) = false := by
        rw [← hest]; exact he1'
      have hof1 : (ourFinSeq (p₁.take i)).isSome = false :=
        ourFinSeq_isSome_false_of_txs_nil _ htx
      have hof2 : (ourFinSeq (p₂.take i)).isSome = false := by
        rw [← ourFinSeq_protoRel hrel_i]; exact hof1
      have hn1 : needsAck a₁ (p₁.take i) r = false := by
        unfold needsAck receiveArrival
        rw [hq1, he1', hof1]
        cases ht : r.taken <;> simp [hfd1, Option.getD_some, lt32_irrefl]
      have hn2 : needsAck a₂ (p₂.take i) r = false := by
        unfold needsAck receiveArrival
        rw [hq2, he2', hof2]
        cases ht : r.taken <;> simp [hfd2, Option.getD_some, lt32_irrefl]
      exact ⟨by rw [hn1, hn2], fun h => by rw [hn1] at h; cases h⟩

end Uniq
end HostCalls
end TcpProtoSpec
