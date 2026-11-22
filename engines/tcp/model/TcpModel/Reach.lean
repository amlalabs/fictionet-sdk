import TcpModel.Steps
import TcpModel.Spec

/-! # The host's reachable states, and `ReceiveDataOk` of every log in them

`Reachable cfg s`: the host states the model reaches from an empty host by
the machine's steps from below and above (each running the timers due
first, `stepBelow`, `stepAbove`), by octets the application writes in
place (`Host.write`), and by its outlets handing over the head of what it
made.

`receiveDataOk_reachable`: in every reachable state, every record's RFC
log, and every log of a record that went away or back to LISTEN, meets
`rfc/tcp`'s `ReceiveDataOk` (RFC 9293 §3.9.1.3 and §3.10.3: RECEIVE returns
the peer's octets in sequence order), for every value of what the
handshake agreed. -/

namespace TcpModel.Reach

open TcpProtoSpec TcpModel.LogFacts TcpModel.Inv TcpModel.Steps

/-- The host states the model reaches. -/
inductive Reachable (cfg : HostConfig) : Host → Prop
  | init : Reachable cfg (Host.init cfg)
  | stepBelow {s : Host} (now : Nat) (xs : List IpUp) : Reachable cfg s →
      Reachable cfg (TcpModel.stepBelow s now xs)
  | stepAbove {s : Host} (now : Nat) (ws : List FromApp) : Reachable cfg s →
      Reachable cfg (TcpModel.stepAbove s now ws)
  | written {s : Host} (h : Handle) (bs : Octets) : Reachable cfg s → Reachable cfg (s.write h bs)
  | upTaken {s : Host} : Reachable cfg s → Reachable cfg { s with up := s.up.tail }
  | downTaken {s : Host} : Reachable cfg s → Reachable cfg { s with down := s.down.tail }

/-- Every record good, every ended log meeting `ReceiveDataOk`. -/
def HostGood (a : Agreed) (s : Host) : Prop :=
  (∀ p ∈ s.slots, Good a p.2.tcb) ∧ (∀ l ∈ s.finished, ReceiveDataOk a l)

/-! ## Decoded segments are short -/

theorem maxSegmentLen_le (net : Network) : maxSegmentLen net ≤ 65535 := by
  cases net <;> simp [maxSegmentLen]

theorem decode_len (net : Network) (bs : Bytes) (seg : Segment) (h : decode net bs = .ok seg) :
    seg.data.length ≤ 65535 := by
  have hm := maxSegmentLen_le net
  by_cases h1 : bs.length < fixedHeaderLen
  · simp [decode, h1] at h
  by_cases h2 : maxSegmentLen net < bs.length
  · simp [decode, h1, h2] at h
  by_cases h3 : (parseHeader bs).dataOffset < 5
  · simp [decode, h1, h2, h3] at h
  by_cases h4 : bs.length < 4 * (parseHeader bs).dataOffset
  · simp [decode, h1, h2, h3, h4] at h
  by_cases h5 : checksumOk net bs = true
  · cases ho : parseOptions (optionArea bs) with
    | error e => simp [decode, h1, h2, h3, h4, h5, ho] at h
    | ok os =>
      simp only [decode, h1, h2, h3, h4, h5, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Except.ok.injEq] at h
      subst h
      simp only [payload, List.length_drop]
      omega
  · simp [decode, h1, h2, h3, h4, h5] at h

/-! ## Slots -/

theorem mem_setSlot {s : Host} {h : Handle} {r : Record} {p : Handle × Record}
    (hp : p ∈ (s.setSlot h r).slots) : (p ∈ s.slots ∧ (p.1 == h) = false) ∨ p.2 = r := by
  simp only [Host.setSlot, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  by_cases hqh : (q.1 == h) = true
  · right; simp [hqh]
  · left
    have hf : (q.1 == h) = false := Bool.eq_false_iff.mpr hqh
    have he : (if (q.1 == h) = true then (h, r) else q) = q := by simp [hf]
    rw [he]
    exact ⟨hq, hf⟩

theorem mem_dropSlot {s : Host} {h : Handle} {p : Handle × Record} (hp : p ∈ (s.dropSlot h).slots) :
    p ∈ s.slots ∧ (p.1 == h) = false := by
  simp only [Host.dropSlot, List.mem_filter, Bool.not_eq_true'] at hp
  exact hp

theorem mem_find {s : Host} {h : Handle} {rc : Record} (hf : s.find h = some rc) :
    ∃ p ∈ s.slots, p.2 = rc := by
  unfold Host.find at hf
  cases hq : s.slots.find? (·.1 == h) with
  | none => rw [hq] at hf; cases hf
  | some q =>
    rw [hq, Option.map_some, Option.some.injEq] at hf
    exact ⟨q, List.mem_of_find?_eq_some hq, hf⟩

/-! ## Carrying out a step -/

theorem settled_of_ok {t : Tcb} (h : Settled t) (u : Tcb) (h1 : u.phase = t.phase)
    (h2 : u.synSent = t.synSent) : Settled u := by
  intro hp
  rw [h1] at hp
  rw [h2]
  exact h hp

theorem goneEntries_quiet (now : Nat) (t : Tcb) (why : Gone) :
    ∀ x ∈ Host.goneEntries now t why, quiet x = true := by
  intro x hx
  unfold Host.goneEntries at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · cases why with
    | closed c =>
      simp only [List.mem_singleton] at hx
      subst hx
      rfl
    | reset => simp at hx
  · rw [List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rfl

/-- A record's step carried out by the host: the slot's other records are
untouched, the record that stays is good after the send pass, and a log
that ends meets `ReceiveDataOk`. -/
theorem apply_good {a : Agreed} {s : Host} {now : Nat} {h : Handle} {r : Record} {st : Tcb.Step}
    (hs1 : ∀ p ∈ s.slots, (p.1 == h) = false → Good a p.2.tcb) (hs2 : ∀ l ∈ s.finished, ReceiveDataOk a l)
    (hst : Ok a (fateTcb st.fate)) : HostGood a (s.apply now h r st) := by
  unfold Host.apply
  split
  · rename_i t ht
    rw [ht] at hst
    refine ⟨fun p hp => ?_, hs2⟩
    rcases mem_setSlot hp with ⟨hp, hph⟩ | hp
    · exact hs1 p hp hph
    · rw [hp]; exact output_good a s.cfg.conn now t hst
  · rename_i t ht
    rw [ht] at hst
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases mem_setSlot hp with ⟨hp, hph⟩ | hp
      · exact hs1 p hp hph
      · rw [hp]
        exact ⟨fresh_ok a _ _ _ _ _ _ _ _ [] (fun _ he => by simp at he) (Or.inl rfl), fresh_settled _ _ _ _ _ _ _ _⟩
    · intro l hl
      simp only [Host.setSlot, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hs2 l hl
      · exact hst.recv
  · rename_i t why ht
    rw [ht] at hst
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hp, hph⟩ := mem_dropSlot hp
      exact hs1 p hp hph
    · intro l hl
      simp only [Host.dropSlot, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hs2 l hl
      · exact receiveDataOk_quiets a _ _ hst.recv (goneEntries_quiet now t why)

theorem good_all {a : Agreed} {s : Host} (hs : HostGood a s) (h : Handle) :
    ∀ p ∈ s.slots, (p.1 == h) = false → Good a p.2.tcb :=
  fun p hp _ => hs.1 p hp

/-! ## A segment from IP -/

theorem segment_good {a : Agreed} {s : Host} {now : Nat} {d : Datagram} {l r : Socket} {seg : Segment}
    (hs : HostGood a s) (hlen : seg.data.length ≤ 65535) : HostGood a (s.segment now d l r seg) := by
  unfold Host.segment
  dsimp only
  split
  · rename_i h rc hc
    have hmem : (h, rc) ∈ s.slots := List.mem_of_find?_eq_some hc
    have hpred := List.find?_some hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpred
    have hg := hs.1 _ hmem
    exact apply_good (good_all hs h) hs.2
      (arrive_ok a s.cfg.conn now rc.tcb _ _ _ hg (fun he => hpred.1.1 (by rw [he])) hlen)
  · split
    · rename_i h rc hc
      have hmem : (h, rc) ∈ s.slots := List.mem_of_find?_eq_some hc
      have hpred := List.find?_some hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hph : rc.tcb.phase = .listen := hpred.1
      obtain ⟨hok, hset⟩ := hs.1 _ hmem
      have hset' : ∀ u : Tcb, u.phase = rc.tcb.phase → Settled u := fun u hu hp => by
        rw [hu, hph] at hp; rcases hp with hp | hp <;> cases hp
      have keepGood : ∀ u : Tcb, Ok a u → u.phase = rc.tcb.phase →
          HostGood a (s.setSlot h { rc with tcb := u }) := fun u hu hup =>
        ⟨fun p hp => by
          rcases mem_setSlot hp with ⟨hp, -⟩ | hp
          · exact hs.1 p hp
          · rw [hp]; exact ⟨hu, hset' u hup⟩, hs.2⟩
      split
      · exact keepGood _ (listen_unprocessed_ok hok now _ _ _ _ (by decide)) rfl
      · split
        · exact keepGood _ (listen_reset_ok hok s.cfg.conn now _ _ _ _ _ _ _ _) rfl
        · split
          · rename_i hn1 hn2 hsyn
            simp only [Bool.or_eq_true, not_or] at hn1
            exact apply_good (good_all hs h) hs.2
              (listenSyn_ok hok hph s.cfg.conn now (dgArrival d seg) (dgBytes d) (Host.recvMore l) l r hsyn
                (Bool.eq_false_iff.mpr hn2) hlen)
          · exact keepGood _ (listen_unprocessed_ok hok now _ _ _ _ (by decide)) rfl
    · split
      · exact hs
      · exact hs

theorem fromIp_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (x : IpUp) :
    HostGood a (s.fromIp now x) := by
  unfold Host.fromIp
  split
  · split
    · exact hs
    · dsimp only
      split
      · exact hs
      · rename_i seg hdec
        exact segment_good hs (decode_len _ _ _ hdec)
  · exact hs

/-! ## The timers -/

theorem tick_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) : HostGood a (s.tick now) := by
  unfold Host.tick
  suffices ∀ (L : List (Handle × Record)) (acc : Host), HostGood a acc →
      HostGood a (L.foldl (fun acc p =>
        match acc.find p.1 with
        | none => acc
        | some rc =>
          match Tcb.tick acc.cfg.conn now rc.tcb with
          | (st, advise) =>
            Host.apply (if advise then { acc with down := acc.down ++
              [.Query (.Advise false rc.tcb.local'.address rc.tcb.remote.address (u8 rc.tcb.diffserv))] }
              else acc) now p.1 rc st) acc) from this s.slots s hs
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons p L ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hacc
    · rename_i rc hf
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hg : Good a rc.tcb := by rw [← hqr]; exact hacc.1 q hq
      have hok := tick_ok a acc.cfg.conn now rc.tcb hg.1
      generalize Tcb.tick acc.cfg.conn now rc.tcb = pr at hok
      obtain ⟨st, adv⟩ := pr
      dsimp only
      split
      · exact apply_good (good_all hacc p.1) hacc.2 hok
      · exact apply_good (good_all hacc p.1) hacc.2 hok

/-! ## The application -/

theorem openLog_quiet (now : Nat) (e : Endpoint) (la : Address) : Quiet (Host.openLog now e la) := by
  intro x hx
  unfold Host.openLog at hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx
  · exact ⟨rfl, rfl⟩
  · cases ha : e.address with
    | some _ => rw [ha] at hx; simp at hx
    | none =>
      rw [ha] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, rfl⟩

/-- A record made and its first step carried out. -/
theorem apply_new {a : Agreed} {s s' : Host} (hs : HostGood a s) (now : Nat) (h : Handle) (rc : Record)
    (hsl : s'.slots = s.slots ++ [(h, rc)]) (hfin : s'.finished = s.finished) (hok : Ok a rc.tcb) :
    HostGood a (s'.apply now h rc (Tcb.Step.keep rc.tcb)) := by
  apply apply_good _ (by rw [hfin]; exact hs.2) hok
  intro p hp hph
  rw [hsl, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hs.1 p hp
  · simp at hph

theorem opening_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (o : Opening) :
    HostGood a (s.opening now o) := by
  cases o with
  | Open e recv send =>
    simp only [Host.opening]
    cases hr : e.remote with
    | none => exact hs
    | some r =>
      dsimp only
      split
      · exact hs
      · split
        · exact hs
        · exact apply_new hs now _ ⟨_, none⟩ rfl rfl
            (fresh_ok a _ _ _ _ _ _ _ _ _ (openLog_quiet now e _) (Or.inr rfl))
  | Listen e recv send =>
    refine ⟨fun p hp => ?_, hs.2⟩
    simp only [Host.opening, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hs.1 p hp
    · exact ⟨fresh_ok a _ _ _ _ _ _ _ _ _ (by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl⟩) (Or.inl rfl),
        fresh_settled _ _ _ _ _ _ _ _⟩

theorem good_setDiffserv {a : Agreed} {t : Tcb} (h : Good a t) (now v : Nat) :
    Good a (Tcb.setDiffserv now v t) :=
  ⟨ok_qe h.1 rfl (qe_snoc _ (qe_refl _) rfl rfl), h.2⟩

theorem good_setTtl {a : Agreed} {t : Tcb} (h : Good a t) (now v : Nat) : Good a (Tcb.setTtl now v t) :=
  ⟨ok_qe h.1 rfl (qe_snoc _ (qe_refl _) rfl rfl), h.2⟩

theorem command_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (c : Command) :
    HostGood a (s.command now c) := by
  cases c with
  | Stream h c =>
    simp only [Host.command]
    cases hf : s.find h with
    | none => exact hs
    | some rc =>
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hg : Good a rc.tcb := by rw [← hqr]; exact hs.1 q hq
      dsimp only
      apply apply_good (good_all hs h) hs.2
      cases c with
      | Send n p => exact send_ok a now _ _ _ rc.tcb hg.1
      | Receive n => exact receive_ok a now _ rc.tcb hg.1
      | Close => exact close_ok a now rc.tcb hg.1
      | Abort => exact abort_ok a s.cfg.conn now rc.tcb hg.1
  | Status h =>
    simp only [Host.command]
    cases s.find h with
    | none => exact hs
    | some rc => exact hs
  | Set h ch =>
    simp only [Host.command]
    cases hf : s.find h with
    | none => exact hs
    | some rc =>
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hg : Good a rc.tcb := by rw [← hqr]; exact hs.1 q hq
      refine ⟨fun p hp => ?_, hs.2⟩
      rcases mem_setSlot hp with ⟨hp, -⟩ | hp
      · exact hs.1 p hp
      · rw [hp]
        dsimp only
        have h1 : Good a (match ch.diffserv with
            | some d => Tcb.setDiffserv now (show Aeneas.Std.U8 from d).val rc.tcb
            | none => rc.tcb) := by
          split
          · exact good_setDiffserv hg _ _
          · exact hg
        cases ch.ttl with
        | some v => exact good_setTtl h1 _ _
        | none => exact h1

theorem fromApp_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (w : FromApp) :
    HostGood a (s.fromApp now w) := by
  cases w with
  | opening o => exact opening_good hs now o
  | command c => exact command_good hs now c

theorem write_good {a : Agreed} {s : Host} (hs : HostGood a s) (h : Handle) (bs : Octets) :
    HostGood a (s.write h bs) := by
  unfold Host.write
  split
  · rename_i rc hf
    obtain ⟨q, hq, hqr⟩ := mem_find hf
    have hg : Good a rc.tcb := by rw [← hqr]; exact hs.1 q hq
    refine ⟨fun p hp => ?_, hs.2⟩
    rcases mem_setSlot hp with ⟨hp, -⟩ | hp
    · exact hs.1 p hp
    · rw [hp]; exact hg
  · exact hs

/-! ## The machine's steps -/

theorem stepBelow_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (xs : List IpUp) :
    HostGood a (stepBelow s now xs) := by
  unfold stepBelow
  dsimp only
  have h0 : HostGood a ({ s with clock := max now s.clock }.tick (max now s.clock)) :=
    tick_good (s := { s with clock := max now s.clock }) hs _
  generalize ({ s with clock := max now s.clock }.tick (max now s.clock)) = s0 at h0
  induction xs generalizing s0 with
  | nil => exact h0
  | cons x xs ih => exact ih _ (fromIp_good h0 _ x)

theorem stepAbove_good {a : Agreed} {s : Host} (hs : HostGood a s) (now : Nat) (ws : List FromApp) :
    HostGood a (stepAbove s now ws) := by
  unfold stepAbove
  dsimp only
  have h0 : HostGood a ({ s with clock := max now s.clock }.tick (max now s.clock)) :=
    tick_good (s := { s with clock := max now s.clock }) hs _
  generalize ({ s with clock := max now s.clock }.tick (max now s.clock)) = s0 at h0
  induction ws generalizing s0 with
  | nil => exact h0
  | cons w ws ih => exact ih _ (fromApp_good h0 _ w)

theorem reachable_good (cfg : HostConfig) (a : Agreed) {s : Host} (h : Reachable cfg s) : HostGood a s := by
  induction h with
  | init => exact ⟨fun p hp => by simp [Host.init] at hp, fun l hl => by simp [Host.init] at hl⟩
  | stepBelow now xs _ ih => exact stepBelow_good ih now xs
  | stepAbove now ws _ ih => exact stepAbove_good ih now ws
  | written h bs _ ih => exact write_good ih h bs
  | upTaken _ ih => exact ih
  | downTaken _ ih => exact ih

/-- RFC 9293 §3.9.1.3 and §3.10.3: in every state the model reaches, every
record's RFC log, and the log of every record that went away or back to
LISTEN, meets `rfc/tcp`'s `ReceiveDataOk`: what RECEIVE returns is the
peer's data in sequence order, never more than RCV.NXT has advanced over,
each octet the one a segment taken carried at its sequence number. -/
theorem receiveDataOk_reachable (cfg : HostConfig) (a : Agreed) {s : Host} (h : Reachable cfg s) :
    (∀ p ∈ s.slots, ReceiveDataOk a p.2.tcb.log) ∧ (∀ l ∈ s.finished, ReceiveDataOk a l) :=
  let hg := reachable_good cfg a h
  ⟨fun p hp => (hg.1 p hp).1.recv, hg.2⟩

#print axioms receiveDataOk_reachable

end TcpModel.Reach
