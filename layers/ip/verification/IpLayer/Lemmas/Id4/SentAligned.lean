import RfcFormIpHostDraws4Places
import IpLayer.Lemmas.Id4.CountedSent

/-! The datagrams a host sent (`State.sent4`) and its record of draws
(`Draws4`) agree step by step (`sentAligned_step`), so the rule a host that
draws from counters keeps over the datagrams it sent
(`Ipv4IdentificationCountedSent`) is the rule `wholeExceptIds4` names over its
draws (`Ipv4IdentificationCounted`, `counted_of_sent`), and that rule at the
last step of a run holds at every step (`runs_keeps_of_last`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The datagrams sent and the draws record agree: the same entries in the same order, each
datagram sent the one drawn at its place, every place inside the draws, and the non-atomic ones
left in the order they were drawn. -/
structure SentAligned (drawn : List Ipv4Datagram) (asent : List (Nat × Nat × Nat))
    (sent : List (Nat × Nat × Ipv4Datagram)) : Prop where
  length : asent.length = sent.length
  drawnAt : ∀ (i t l p : Nat), asent[i]? = some (t, l, p) → ∃ d, drawn[p]? = some d ∧ sent[i]? = some (t, l, d)
  inside : ∀ (t l p : Nat), (t, l, p) ∈ asent → p < drawn.length
  order : ∀ (i j t1 l1 p1 t2 l2 p2 : Nat) (d1 d2 : Ipv4Datagram), i < j →
    asent[i]? = some (t1, l1, p1) → asent[j]? = some (t2, l2, p2) →
    drawn[p1]? = some d1 → drawn[p2]? = some d2 → ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → p1 < p2

/-- Of two lists, the first has no more entries passing `P` than the second
has passing `Q` when each entry of the first passing `P` names (`f`) an entry
of the second passing `Q`, later entries later ones. -/
theorem filter_length_le_of_mono {α β : Type} (P : α → Bool) (Q : β → Bool) :
    ∀ (xs : List α) (ys : List β) (f : Nat → Nat),
      (∀ k x, xs[k]? = some x → P x = true → ∃ y, ys[f k]? = some y ∧ Q y = true) →
      (∀ k1 k2 x1 x2, k1 < k2 → xs[k1]? = some x1 → xs[k2]? = some x2 → P x1 = true →
        P x2 = true → f k1 < f k2) →
      (xs.filter P).length ≤ (ys.filter Q).length
  | [], _, _, _, _ => by simp
  | x :: xs, ys, f, maps, mono => by
      by_cases px : P x = true
      · obtain ⟨y, hy, qy⟩ := maps 0 x (by simp) px
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hy
        have split : ys = ys.take (f 0) ++ ys[f 0] :: ys.drop (f 0 + 1) := by
          rw [← List.drop_eq_getElem_cons hl, List.take_append_drop]
        have ih := filter_length_le_of_mono P Q xs (ys.drop (f 0 + 1)) (fun k => f (k + 1) - (f 0 + 1))
          (fun k x' hx' px' => by
            obtain ⟨y', hy', qy'⟩ := maps (k + 1) x' (by simpa using hx') px'
            have lt := mono 0 (k + 1) x x' (by omega) (by simp) (by simpa using hx') px px'
            refine ⟨y', ?_, qy'⟩
            rw [List.getElem?_drop, show f 0 + 1 + (f (k + 1) - (f 0 + 1)) = f (k + 1) by omega]
            exact hy')
          (fun k1 k2 x1 x2 lt h1 h2 p1 p2 => by
            have a := mono 0 (k1 + 1) x x1 (by omega) (by simp) (by simpa using h1) px p1
            have b := mono (k1 + 1) (k2 + 1) x1 x2 (by omega) (by simpa using h1) (by simpa using h2) p1 p2
            omega)
        rw [split]
        simp only [List.filter_cons, px, ↓reduceIte, List.length_cons, List.filter_append,
          List.length_append, qy]
        omega
      · have ih := filter_length_le_of_mono P Q xs ys (fun k => f (k + 1))
          (fun k x' hx' px' => maps (k + 1) x' (by simpa using hx') px')
          (fun k1 k2 x1 x2 lt h1 h2 p1 p2 =>
            mono (k1 + 1) (k2 + 1) x1 x2 (by omega) (by simpa using h1) (by simpa using h2) p1 p2)
        simp only [List.filter_cons, px]
        simpa using ih

private theorem between_get {α : Type} {xs : List α} {i n k : Nat} {x : α}
    (h : ((xs.drop i).take n)[k]? = some x) : k < n ∧ xs[i + k]? = some x := by
  rw [List.getElem?_take] at h
  split at h
  · exact ⟨‹_›, by rwa [List.getElem?_drop] at h⟩
  · simp at h

/-- Between two non-atomic datagrams sent, the draws of a counter in the
datagrams sent are no more than in the draws between their places. -/
theorem draws_le_drawn {counter : BitVec 32 → BitVec 32 → Nat → Nat} {drawn : List Ipv4Datagram}
    {asent : List (Nat × Nat × Nat)} {sent : List (Nat × Nat × Ipv4Datagram)}
    (al : SentAligned drawn asent sent) {i j t1 l1 p1 t2 l2 p2 : Nat} {d1 d2 : Ipv4Datagram}
    (lt : i < j) (hi : asent[i]? = some (t1, l1, p1)) (hj : asent[j]? = some (t2, l2, p2))
    (hd1 : drawn[p1]? = some d1) (hd2 : drawn[p2]? = some d2) (na1 : ¬ Ipv4Atomic d1)
    (na2 : ¬ Ipv4Atomic d2) (b : Nat) :
    ipv4IdDraws counter b ((sent.drop (i + 1)).take (j - (i + 1))) ≤
      (((drawn.drop (p1 + 1)).take (p2 - (p1 + 1))).filter fun d =>
        let h := d.header
        !(h.df && !h.mf && h.fragmentOffset.toNat == 0) &&
          counter h.src h.dst h.protocol.toNat == b).length := by
  have get : ∀ k x, ((sent.drop (i + 1)).take (j - (i + 1)))[k]? = some x →
      (!(x.2.2.header.df && !x.2.2.header.mf && x.2.2.header.fragmentOffset.toNat == 0)) = true →
      ∃ pk, asent[i + 1 + k]? = some (x.1, x.2.1, pk) ∧ drawn[pk]? = some x.2.2 ∧
        p1 < pk ∧ pk < p2 := by
    intro k x hx nx
    obtain ⟨kl, hs⟩ := between_get hx
    have len : i + 1 + k < asent.length := al.length ▸ (List.getElem?_eq_some_iff.mp hs).1
    have hak := List.getElem?_eq_getElem len
    generalize asent[i + 1 + k] = v at hak
    obtain ⟨tk, lk, pk⟩ := v
    obtain ⟨dk, hdk, hsk⟩ := al.drawnAt _ tk lk pk hak
    rw [hs] at hsk
    cases hsk
    have nak := (not_ipv4Atomic_iff dk).1 nx
    exact ⟨pk, hak, hdk, al.order i (i + 1 + k) _ _ _ _ _ _ d1 dk (by omega) hi hak hd1 hdk na1 nak,
      al.order (i + 1 + k) j _ _ _ _ _ _ dk d2 (by omega) hak hj hdk hd2 nak na2⟩
  unfold ipv4IdDraws
  refine filter_length_le_of_mono _ _ _ _
    (fun k => ((asent[i + 1 + k]?.map (·.2.2)).getD 0) - (p1 + 1)) ?_ ?_
  · intro k x hx px
    simp only [Bool.and_eq_true] at px
    obtain ⟨pk, hak, hdk, lo, hi'⟩ := get k x hx px.1
    refine ⟨x.2.2, ?_, ?_⟩
    · simp only [hak, Option.map_some, Option.getD_some]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show p1 + 1 + (pk - (p1 + 1)) = pk by omega]
      exact hdk
    · simp only [Bool.and_eq_true]
      exact px
  · intro k1 k2 x1 x2 lt h1 h2 px1 px2
    simp only [Bool.and_eq_true] at px1 px2
    obtain ⟨pa, ha, hda, loa, -⟩ := get k1 x1 h1 px1.1
    obtain ⟨pb, hb, hdb, -, -⟩ := get k2 x2 h2 px2.1
    have := al.order (i + 1 + k1) (i + 1 + k2) _ _ _ _ _ _ _ _ (by omega) ha hb hda hdb
      ((not_ipv4Atomic_iff _).1 px1.1) ((not_ipv4Atomic_iff _).1 px2.1)
    simp only [ha, hb, Option.map_some, Option.getD_some]
    omega

/-- The rule a host that draws from counters keeps over the datagrams it sent,
in the order of their times, is `Ipv4IdentificationCounted` over its draws
when the two agree. -/
theorem counted_of_sent {counter : BitVec 32 → BitVec 32 → Nat → Nat} {drawn : List Ipv4Datagram}
    {asent : List (Nat × Nat × Nat)} {sent : List (Nat × Nat × Ipv4Datagram)}
    (h : Ipv4IdentificationCountedSent counter sent)
    (ordered : ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i < j → sent[i]? = some (t1, l1, d1) →
      sent[j]? = some (t2, l2, d2) → t1 ≤ t2)
    (al : SentAligned drawn asent sent) : Ipv4IdentificationCounted counter drawn asent := by
  refine ⟨fun t l p m => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨d, -, hs⟩ := al.drawnAt i t l p hi
    exact h.1 t l d (List.mem_of_getElem? hs)
  · intro i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same
    obtain ⟨e1, he1, hs1⟩ := al.drawnAt i _ _ _ hi
    obtain ⟨e2, he2, hs2⟩ := al.drawnAt j _ _ _ hj
    rw [hd1, Option.some.injEq] at he1
    rw [hd2, Option.some.injEq] at he2
    subst he1 he2
    dsimp only
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have pl := al.order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 na1 na2
      rw [Nat.min_eq_left (Nat.le_of_lt pl), Nat.max_eq_right (Nat.le_of_lt pl)]
      exact Nat.le_trans (h.2 i j t1 t2 l1 l2 d1 d2 lt hs1 hs2 na1 na2 live same)
        (draws_le_drawn al lt hi hj hd1 hd2 na1 na2 _)
    · have pl := al.order j i t2 l2 p2 t1 l1 p1 d2 d1 gt hj hi hd2 hd1 na2 na1
      have back := ordered j i t2 t1 l2 l1 d2 d1 gt hs2 hs1
      have pos := h.1 t2 l2 d2 (List.mem_of_getElem? hs2)
      have key : ipv4IdCounterOf counter d2 = ipv4IdCounterOf counter d1 := by
        simp only [ipv4IdCounterOf, same.1, same.2.1, same.2.2.1]
      have c := h.2 j i t2 t1 l2 l1 d2 d1 gt hs2 hs1 na2 na1 (by omega)
        ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, same.2.2.2.symm⟩
      rw [key] at c
      rw [Nat.min_eq_right (Nat.le_of_lt pl), Nat.max_eq_left (Nat.le_of_lt pl)]
      exact Nat.le_trans c (draws_le_drawn al gt hj hi hd2 hd1 na2 na1 _)

theorem sentAligned_start : SentAligned [] [] [] where
  length := rfl
  drawnAt := by simp
  inside := by simp
  order := by simp

theorem getElem?_of_prefix {α : Type} {xs ys : List α} (pre : xs <+: ys) {p : Nat}
    (hp : p < xs.length) : ys[p]? = xs[p]? := by
  obtain ⟨t, rfl⟩ := pre
  exact List.getElem?_append_left hp

/-- The record keeps agreeing with the datagrams sent when more is drawn. -/
theorem SentAligned.grow {drawn drawn' : List Ipv4Datagram} {asent : List (Nat × Nat × Nat)}
    {sent : List (Nat × Nat × Ipv4Datagram)} (al : SentAligned drawn asent sent)
    (pre : drawn <+: drawn') : SentAligned drawn' asent sent where
  length := al.length
  drawnAt i t l p h := by
    obtain ⟨d, hd, hs⟩ := al.drawnAt i t l p h
    exact ⟨d, by rw [getElem?_of_prefix pre (List.getElem?_eq_some_iff.mp hd).1]; exact hd, hs⟩
  inside t l p m := Nat.lt_of_lt_of_le (al.inside t l p m) pre.length_le
  order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 := by
    rw [getElem?_of_prefix pre (al.inside _ _ _ (List.mem_of_getElem? hi))] at hd1
    rw [getElem?_of_prefix pre (al.inside _ _ _ (List.mem_of_getElem? hj))] at hd2
    exact al.order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2

/-- A datagram sent as it draws its Identification: a new draw at the end of
the draws and the last entry sent, in both lists. -/
theorem SentAligned.snoc {drawn : List Ipv4Datagram} {asent : List (Nat × Nat × Nat)}
    {sent : List (Nat × Nat × Ipv4Datagram)} (al : SentAligned drawn asent sent)
    (x : Nat × Nat × Ipv4Datagram) :
    SentAligned (drawn ++ [x.2.2]) (asent ++ [(x.1, x.2.1, drawn.length)]) (sent ++ [x]) where
  length := by simp [al.length]
  drawnAt i t l p h := by
    rcases getElem?_snoc_cases h with ⟨il, h⟩ | ⟨rfl, hx⟩
    · obtain ⟨d, hd, hs⟩ := al.drawnAt i t l p h
      refine ⟨d, ?_, ?_⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1]
        exact hd
      · rw [List.getElem?_append_left (by rw [← al.length]; exact il)]
        exact hs
    · obtain ⟨rfl, rfl, rfl⟩ := hx
      refine ⟨x.2.2, by simp, ?_⟩
      rw [al.length]
      simp
  inside t l p m := by
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at m
    rcases m with m | ⟨-, -, rfl⟩
    · simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (al.inside t l p m)
    · simp
  order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 na1 na2 := by
    rcases getElem?_snoc_cases hj with ⟨_, hj⟩ | ⟨rfl, hx⟩
    · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
      · have q1 := al.inside _ _ _ (List.mem_of_getElem? hi)
        have q2 := al.inside _ _ _ (List.mem_of_getElem? hj)
        rw [List.getElem?_append_left q1] at hd1
        rw [List.getElem?_append_left q2] at hd2
        exact al.order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 na1 na2
      · omega
    · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
      · obtain ⟨-, -, rfl⟩ := hx
        exact al.inside _ _ _ (List.mem_of_getElem? hi)
      · omega

/-- An atomic datagram drawn at the place `p` is sent: the last entry sent, at
its own place. -/
theorem SentAligned.leave {drawn : List Ipv4Datagram} {asent : List (Nat × Nat × Nat)}
    {sent : List (Nat × Nat × Ipv4Datagram)} (al : SentAligned drawn asent sent) {t l p : Nat}
    {d : Ipv4Datagram} (hd : drawn[p]? = some d) (atomic : Ipv4Atomic d) :
    SentAligned drawn (asent ++ [(t, l, p)]) (sent ++ [(t, l, d)]) where
  length := by simp [al.length]
  drawnAt i t' l' p' h := by
    rcases getElem?_snoc_cases h with ⟨il, h⟩ | ⟨rfl, hx⟩
    · obtain ⟨d', hd', hs⟩ := al.drawnAt i t' l' p' h
      exact ⟨d', hd', by rw [List.getElem?_append_left (by rw [← al.length]; exact il)]; exact hs⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨d, hd, by rw [al.length]; simp⟩
  inside t' l' p' m := by
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at m
    rcases m with m | ⟨-, -, rfl⟩
    · exact al.inside t' l' p' m
    · exact (List.getElem?_eq_some_iff.mp hd).1
  order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 na1 na2 := by
    rcases getElem?_snoc_cases hj with ⟨_, hj⟩ | ⟨rfl, hx⟩
    · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
      · exact al.order i j t1 l1 p1 t2 l2 p2 d1 d2 lt hi hj hd1 hd2 na1 na2
      · omega
    · obtain ⟨-, -, rfl⟩ := hx
      rw [hd, Option.some.injEq] at hd2
      subst hd2
      exact absurd atomic na2

theorem sentAligned_send :
    ∀ (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) (sent : List (Nat × Nat × Ipv4Datagram)),
      SentAligned a.drawn a.sent sent → SentAligned (a.send added).drawn (a.send added).sent (sent ++ added)
  | [], a, sent, al => by simpa [Draws4.send] using al
  | x :: xs, a, sent, al => by
      have step := sentAligned_send xs
        { a with drawn := a.drawn ++ [x.2.2], sent := a.sent ++ [(x.1, x.2.1, a.drawn.length)] }
        (sent ++ [x]) (al.snoc x)
      rw [List.append_cons]
      exact step

theorem draws4_owe_sent (ch : Choices) :
    ∀ (fs : List StackBoundary.Frame) (a : Draws4), (a.owe ch fs).sent = a.sent
  | [], _ => rfl
  | f :: fs, a => by
      have h := draws4_owe_sent ch fs (a.oweOne ch f)
      have one : (a.oweOne ch f).sent = a.sent := by
        unfold Draws4.oweOne
        split <;> rfl
      exact h.trans one

/-- A step that keeps the list of IPv4 datagrams sent keeps the record's. -/
theorem draws4_next_sent_keep {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} {a : Draws4}
    (hs : q'.sent4 = q.sent4) : (a.next H ch q e q').sent = a.sent := by
  have hd : q'.sent4.drop q.sent4.length = [] := by simp [hs]
  unfold Draws4.next
  split
  · rw [hd]
    rfl
  · rw [hd]
    unfold Draws4.out
    split <;> simp
  all_goals first
    | rfl
    | exact draws4_owe_sent ch _ a
    | split <;> rfl

theorem sentAligned_keep {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} {a : Draws4}
    (al : SentAligned a.drawn a.sent q.sent4) (hs : q'.sent4 = q.sent4) :
    SentAligned (a.next H ch q e q').drawn (a.next H ch q e q').sent q'.sent4 := by
  rw [hs, draws4_next_sent_keep hs]
  exact al.grow (draws4_next_prefix H ch q e q' a).1

theorem sent4_kept {q q₁ : State} (h : q₁.sent4 = ({ q with sent4 := [] } : State).sent4) :
    ({ q₁ with sent4 := q.sent4 ++ q₁.sent4 } : State).sent4 = q.sent4 := by
  simp only at h
  simp [h]

/-- An IPv4 message that leaves by `out` leaves at the place of its own draw,
when the record's waiting messages match the messages owed (`Places4`). -/
theorem out_placed {H : Hosts} {ch : Choices} {q q₁ : State} {a : Draws4} {now : Nat}
    {f : StackBoundary.Frame} (inv : Places4 ch q a)
    (step : HostStep H ch { q with sent4 := [] } (.out now f) q₁) (left : q₁.sent4 ≠ []) :
    ∃ p d, a.waiting.head? = some (some p) ∧ a.drawn[p]? = some d ∧ owedDatagram4 ch f = some d ∧
      q₁.sent4 = [(now, (H.now q).mdl, d)] := by
  simp only [HostStep, Step] at step
  obtain ⟨rest, paths, ho, -, -, -, -, hif⟩ := step
  split at hif
  · subst hif
    simp at left
  · rename_i h6
    obtain ⟨d, hd, -, rfl⟩ := hif
    have h0 : d.header.fragmentOffset.toNat = 0 := by
      by_contra h0
      simp [h0] at left
    have hdf : owedDatagram4 ch f = some d := by
      simp [owedDatagram4, h6, hd, h0]
    have ho' : q.owed = f :: rest := ho
    unfold Places4 at inv
    rw [ho'] at inv
    generalize hw : a.waiting = ws at inv
    cases inv with
    | cons hp _ =>
        unfold Placed4 at hp
        simp only [hdf] at hp
        obtain ⟨p, rfl, hp⟩ := hp
        exact ⟨p, d, rfl, hp, hdf, by simp [h0, Hosts.now]⟩

/-- A step of the host keeps the record of draws agreeing with the datagrams
sent, when an IPv4 message that leaves by `out` is atomic. -/
theorem sentAligned_step {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} {a : Draws4}
    (step : HostStepAnyIds4 H ch q e q') (al : SentAligned a.drawn a.sent q.sent4)
    (places : Places4 ch q a)
    (owedAtomic : ∀ t f, e = .out t f → ∀ d, owedDatagram4 ch f = some d → Ipv4Atomic d) :
    SentAligned (a.next H ch q e q').drawn (a.next H ch q e q').sent q'.sent4 := by
  obtain ⟨q₁, s, rfl⟩ := step
  cases e with
  | send4 now clockMs req r frames u =>
      simp only [Draws4.next, List.drop_left]
      exact sentAligned_send _ a _ al
  | send4Refused now clockMs req why =>
      simp only [HostStep, Step] at s
      obtain ⟨-, -, rfl⟩ := s
      exact sentAligned_keep al (by simp)
  | out now f =>
      by_cases left : q₁.sent4 = []
      · exact sentAligned_keep al (by simp [left])
      · obtain ⟨p, d, hw, hd, hf, hs⟩ := out_placed places s left
        simp only [Draws4.next, List.drop_left, hs, Draws4.out, hw]
        exact al.leave hd (owedAtomic now f rfl d hf)
  | recv4 p link out => exact sentAligned_keep al (sent4_kept (keeps_recv4 H ch _ _ p link out s))
  | recv6 p group out => exact sentAligned_keep al (sent4_kept (keeps_recv6 H ch _ _ p group out s))
  | reject6 now p group e owe => exact sentAligned_keep al (sent4_kept (keeps_reject6 H ch _ _ now p group e owe s))
  | icmp4 now p link out act owe => exact sentAligned_keep al (sent4_kept (keeps_icmp4 H ch _ _ now p link out act owe s))
  | icmp6 now p group out act owe => exact sentAligned_keep al (sent4_kept (keeps_icmp6 H ch _ _ now p group out act owe s))
  | handBack4 now p link why owe => exact sentAligned_keep al (sent4_kept (keeps_handBack4 H ch _ _ now p link why owe s))
  | handBack6 now p link why owe => exact sentAligned_keep al (sent4_kept (keeps_handBack6 H ch _ _ now p link why owe s))
  | send4Unsent now clockMs req why nextHop bytes tos => exact sentAligned_keep al (sent4_kept (keeps_send4Unsent H ch _ _ now clockMs req why nextHop bytes tos s))
  | send6 now req frames u => exact sentAligned_keep al (sent4_kept (keeps_send6 H ch _ _ now req frames u s))
  | send6Unsent now req why nextHop bytes tos => exact sentAligned_keep al (sent4_kept (keeps_send6Unsent H ch _ _ now req why nextHop bytes tos s))
  | send6Refused req why => exact sentAligned_keep al (sent4_kept (keeps_send6Refused H ch _ _ req why s))
  | errorBack protocol e => exact sentAligned_keep al (sent4_kept (keeps_errorBack H ch _ _ protocol e s))
  | outUnsent f why => exact sentAligned_keep al (sent4_kept (keeps_outUnsent H ch _ _ f why s))
  | outTooBig now f => exact sentAligned_keep al (sent4_kept (keeps_outTooBig H ch _ _ now f s))
  | frag4 now p link => exact sentAligned_keep al (sent4_kept (keeps_frag4 H ch _ _ now p link s))
  | discardOverlap4 now p link => exact sentAligned_keep al (sent4_kept (keeps_discardOverlap4 H ch _ _ now p link s))
  | completeReasm4 k full link out => exact sentAligned_keep al (sent4_kept (keeps_completeReasm4 H ch _ _ k full link out s))
  | completeReasmIcmp4 now k full link out act owe => exact sentAligned_keep al (sent4_kept (keeps_completeReasmIcmp4 H ch _ _ now k full link out act owe s))
  | dropReasm4 k => exact sentAligned_keep al (sent4_kept (keeps_dropReasm4 H ch _ _ k s))
  | dropFull4 now p link => exact sentAligned_keep al (sent4_kept (keeps_dropFull4 H ch _ _ now p link s))
  | expireReasm4 now k owe => exact sentAligned_keep al (sent4_kept (keeps_expireReasm4 H ch _ _ now k owe s))
  | frag6 now p group position field => exact sentAligned_keep al (sent4_kept (keeps_frag6 H ch _ _ now p group position field s))
  | completeReasm6 k full group out => exact sentAligned_keep al (sent4_kept (keeps_completeReasm6 H ch _ _ k full group out s))
  | completeReasmIcmp6 now k full group out act owe => exact sentAligned_keep al (sent4_kept (keeps_completeReasmIcmp6 H ch _ _ now k full group out act owe s))
  | completeReasmFrag6 now k full group position field => exact sentAligned_keep al (sent4_kept (keeps_completeReasmFrag6 H ch _ _ now k full group position field s))
  | completeReasmReject6 now k full group e owe => exact sentAligned_keep al (sent4_kept (keeps_completeReasmReject6 H ch _ _ now k full group e owe s))
  | dropReasm6 k => exact sentAligned_keep al (sent4_kept (keeps_dropReasm6 H ch _ _ k s))
  | dropFull6 now p group => exact sentAligned_keep al (sent4_kept (keeps_dropFull6 H ch _ _ now p group s))
  | releaseHeld now k packet4 => exact sentAligned_keep al (sent4_kept (keeps_releaseHeld H ch _ _ now k packet4 s))
  | expireReasm6 now k owe => exact sentAligned_keep al (sent4_kept (keeps_expireReasm6 H ch _ _ now k owe s))
  | advice sense k => exact sentAligned_keep al (sent4_kept (keeps_advice H ch _ _ sense k s))
  | linkFailure f => exact sentAligned_keep al (sent4_kept (keeps_linkFailure H ch _ _ f s))
  | linkUnreachable nextHop => exact sentAligned_keep al (sent4_kept (keeps_linkUnreachable H ch _ _ nextHop s))
  | raise now k pmtu => exact sentAligned_keep al (sent4_kept (keeps_raise H ch _ _ now k pmtu s))
  | forget now k => exact sentAligned_keep al (sent4_kept (keeps_forget H ch _ _ now k s))
  | maxSizes k mmsR mmsS => exact sentAligned_keep al (sent4_kept (keeps_maxSizes H ch _ _ k mmsR mmsS s))
  | linkMtu l => exact sentAligned_keep al (sent4_kept (keeps_linkMtu H ch _ _ l s))
  | linkAddress r => exact sentAligned_keep al (sent4_kept (keeps_linkAddress H ch _ _ r s))
  | setAcquiring4 acquiring => exact sentAligned_keep al (sent4_kept (keeps_setAcquiring4 H ch _ _ acquiring s))
  | setLoopback loopback => exact sentAligned_keep al (sent4_kept (keeps_setLoopback H ch _ _ loopback s))
  | setReassemblyTimeout ms ok => exact sentAligned_keep al (sent4_kept (keeps_setReassemblyTimeout H ch _ _ ms ok s))
  | setAnyIp on => exact sentAligned_keep al (sent4_kept (keeps_setAnyIp H ch _ _ on s))
  | setGateway4 gateway learned => exact sentAligned_keep al (sent4_kept (keeps_setGateway4 H ch _ _ gateway learned s))
  | pathTooBig now r => exact sentAligned_keep al (sent4_kept (keeps_pathTooBig H ch _ _ now r s))
  | age now keep4 keep6 => exact sentAligned_keep al (sent4_kept (keeps_age H ch _ _ now keep4 keep6 s))

/-- `Ipv4IdentificationCounted` holds of the draws and the datagrams sent up
to any earlier point. -/
theorem counted_prefix {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {drawn drawn' : List Ipv4Datagram} {sent sent' : List (Nat × Nat × Nat)}
    (h : Ipv4IdentificationCounted counter drawn' sent') (hd : drawn <+: drawn') (hs : sent <+: sent') :
    Ipv4IdentificationCounted counter drawn sent := by
  refine ⟨fun t l p m => h.1 t l p (hs.subset m), ?_⟩
  intro i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same
  have q1 := (List.getElem?_eq_some_iff.mp hd1).1
  have q2 := (List.getElem?_eq_some_iff.mp hd2).1
  have c := h.2 i j t1 t2 l1 l2 p1 p2 d1 d2 ne
    (by rw [getElem?_of_prefix hs (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
    (by rw [getElem?_of_prefix hs (List.getElem?_eq_some_iff.mp hj).1]; exact hj)
    (by rw [getElem?_of_prefix hd q1]; exact hd1)
    (by rw [getElem?_of_prefix hd q2]; exact hd2) na1 na2 early live same
  obtain ⟨rest, rfl⟩ := hd
  dsimp only at c ⊢
  have lo : min p1 p2 + 1 ≤ drawn.length := by omega
  rw [List.drop_append_of_le_length lo,
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)] at c
  exact c

/-- A step of the host with its record of draws, the record read off the step
(`Draws4.next`), with no rule for the IPv4 Identifications. -/
def StepDraws4Any (H : Hosts) (ch : Choices) : State × Draws4 → Ev → State × Draws4 → Prop
  | (q, a), e, (q', a') => HostStepAnyIds4 H ch q e q' ∧ a' = a.next H ch q e q'

theorem runs_keeps_of_prefix {H : Hosts} {ch : Choices} {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {P : State × Draws4 → Prop} {l : List Ev} {x : State × Draws4}
    (r : Rfc.Runs P (StepDraws4Any H ch) l x) {last : Draws4} (hd : x.2.drawn <+: last.drawn)
    (hs : x.2.sent <+: last.sent) (c : Ipv4IdentificationCounted counter last.drawn last.sent) :
    Rfc.Runs P (StepDraws4 (fun _ a => Ipv4IdentificationCounted counter a.drawn a.sent) H ch) l x := by
  revert hd hs
  induction r with
  | nil start => exact fun _ _ => .nil start
  | @snoc log p p' e _ step ih =>
      intro hd hs
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      obtain ⟨s, rfl⟩ := step
      have pre := draws4_next_prefix H ch q e q' a
      exact .snoc (ih (pre.1.trans hd) (pre.2.trans hs)) ⟨s, rfl, fun _ => counted_prefix c hd hs⟩

/-- A run of the host with its record of draws whose last record meets
`Ipv4IdentificationCounted` is a run of `StepDraws4` with that rule at every
step: every earlier record is a prefix of the last. -/
theorem runs_keeps_of_last {H : Hosts} {ch : Choices} {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {P : State × Draws4 → Prop} {l : List Ev} {q : State} {a : Draws4}
    (r : Rfc.Runs P (StepDraws4Any H ch) l (q, a))
    (last : Ipv4IdentificationCounted counter a.drawn a.sent) :
    Rfc.Runs P (StepDraws4 (fun _ a => Ipv4IdentificationCounted counter a.drawn a.sent) H ch) l (q, a) :=
  runs_keeps_of_prefix r (List.prefix_refl _) (List.prefix_refl _) last

end FictionetSpec.Ip.Host.Whole
