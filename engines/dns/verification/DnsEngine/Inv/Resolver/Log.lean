import DnsEngine.Inv.Resolver.LogFrame

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolverInv DnsEngineCancel DnsResolverRecord

namespace DnsResolverLog

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Usize}

/-! ## Facts about the records -/

theorem lastSend_append (es fs : List BEv) :
    lastSend (es ++ fs) = fs.foldl lastStep (lastSend es) := by
  unfold lastSend; rw [List.foldl_append]

theorem sendCount_append (es fs : List BEv) : sendCount (es ++ fs) = sendCount es + sendCount fs := by
  unfold sendCount; exact List.countP_append

@[simp] theorem sendCount_send (t : Nat) : sendCount [.send t] = 1 := rfl
@[simp] theorem sendCount_reply : sendCount [.reply] = 0 := rfl
@[simp] theorem sendCount_nil : sendCount [] = 0 := rfl

theorem lastSend_snoc_send (es : List BEv) (t : Nat) : lastSend (es ++ [.send t]) = some t := by
  rw [lastSend_append]; rfl

theorem lastSend_snoc_reply (es : List BEv) : lastSend (es ++ [.reply]) = none := by
  rw [lastSend_append]; rfl

/-- A record with no queries: no last query. -/
theorem lastSend_no_send : ∀ (es : List BEv), (∀ t, BEv.send t ∉ es) → ∀ acc,
    es.foldl lastStep acc = if es = [] then acc else none := by
  intro es
  induction es with
  | nil => intro _ acc; rfl
  | cons e es ih =>
    intro h acc
    cases e with
    | send t => exact absurd (List.mem_cons_self) (h t)
    | reply =>
      simp only [List.foldl_cons]
      rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      split <;> simp_all [lastStep]

/-- `BOk` of a record holds of its first part. -/
theorem BOk.prefix {m : Nat} {es fs : List BEv} (h : BOk m (es ++ fs)) : BOk m es := by
  intro k t hk t0 hl
  have hlt : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  apply h k t (by rw [List.getElem?_append_left hlt]; exact hk) t0
  rwa [List.take_append_of_le_length (by omega)]

/-- One more query keeps `BOk` when it goes at least `m` after the last query
no reply followed. -/
theorem BOk.snoc_send {m : Nat} {es : List BEv} {t : Nat} (h : BOk m es)
    (ht : ∀ t0, lastSend es = some t0 → t0 + m ≤ t) : BOk m (es ++ [.send t]) := by
  intro k t' hk t0 hl
  by_cases hlt : k < es.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (by omega)] at hl
    exact h k t' hk t0 hl
  · have hke : k = es.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
    subst hke
    rw [List.getElem?_append_right (le_refl _)] at hk
    simp at hk
    subst hk
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at hl
    exact ht t0 hl

/-- A reply keeps `BOk`. -/
theorem BOk.snoc_reply {m : Nat} {es : List BEv} (h : BOk m es) : BOk m (es ++ [.reply]) := by
  intro k t hk t0 hl
  by_cases hlt : k < es.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (by omega)] at hl
    exact h k t hk t0 hl
  · have hke : k = es.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
    subst hke
    rw [List.getElem?_append_right (le_refl _)] at hk
    simp at hk

/-! ## Keeping `Inv2` -/

theorem qsends_filter (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) :
    xs.filterMap (qsendOf h d now) = (xs.filter isQuery).filterMap (qsendOf h d now) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Query h' r id q opt => simp only [List.filter_cons, isQuery, ↓reduceIte, List.filterMap_cons]; rw [ih]
    | _ => simp only [List.filter_cons, isQuery, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, qsendOf]; exact ih

theorem record_filter (tr : List (LEv S)) (xs ys : List Queued) (now : Nat) (h : U64)
    (d : Dns.Endpoint) (hq : ys.filter isQuery = xs.filter isQuery) :
    recordOfServer tr ys now h d = recordOfServer tr xs now h d := by
  unfold recordOfServer
  rw [qsends_filter _ _ _ ys, qsends_filter _ _ _ xs, hq]

theorem mem_filter_query {xs ys : List Queued} (hq : ys.filter isQuery = xs.filter isQuery)
    {x : Queued} (hx : x ∈ ys) (hxq : isQuery x = true) : x ∈ xs := by
  have : x ∈ ys.filter isQuery := List.mem_filter.mpr ⟨hx, hxq⟩
  rw [hq] at this
  exact (List.mem_filter.mp this).1

theorem qIs_query {h : U64} {x : Queued} (hx : qIs h x = true) : isQuery x = true := by
  cases x <;> simp_all [qIs, isQuery]

theorem countP_qIs_filter (h : U64) (xs : List Queued) :
    xs.countP (qIs h) = (xs.filter isQuery).countP (qIs h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.countP_cons, List.filter_cons, isQuery, qIs, ih]

theorem workOf_filter (tr : List (LEv S)) (xs ys : List Queued) (h : U64)
    (hq : ys.filter isQuery = xs.filter isQuery) : workOf tr ys h = workOf tr xs h := by
  unfold workOf; rw [countP_qIs_filter h ys, countP_qIs_filter h xs, hq]

theorem countP_qTcp_filter (xs ys : List Queued)
    (s : Dns L S A C Q P X) (h : U64) (d : Dns.Endpoint)
    (hq : ys.filter isQuery = xs.filter isQuery) :
    ys.countP (qTcpTo s h d) = xs.countP (qTcpTo s h d) := by
  have : ∀ zs : List Queued, zs.countP (qTcpTo s h d) = (zs.filter isQuery).countP (qTcpTo s h d) := by
    intro zs
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      cases x with
      | Query h' r id q o => simp [List.countP_cons, List.filter_cons, isQuery, ih]
      | _ => simp [List.countP_cons, List.filter_cons, isQuery, qTcpTo, ih]
  rw [this ys, this xs, hq]

/-- No query is queued. -/
def NoQ (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, isQuery x = false

/-- Whether a queued output is a failure. -/
def isFailed : Queued → Bool
  | .Failed .. => true
  | _ => false

/-- What a step keeps of the queue: the same queries, and each failure kept or
one with an allowed reason. -/
def QKeep (tr : List (LEv S)) (s s' : Dns L S A C Q P X) : Prop :=
  ∀ ys, QueueProofs.Holds s'.output ys →
    ∃ xs, QueueProofs.Holds s.output xs ∧ ys.filter isQuery = xs.filter isQuery ∧
      ∀ hh why, Queued.Failed hh why ∈ ys → Queued.Failed hh why ∈ xs ∨
        FailReason s'.config tr hh why s'.now.val

theorem QKeep.same {tr : List (LEv S)} {s s' : Dns L S A C Q P X}
    (ho : s'.output = s.output) : QKeep tr s s' :=
  fun ys hys => ⟨ys, ho ▸ hys, rfl, fun _ _ hm => Or.inl hm⟩

/-- A state with the same live rows, clock and queued queries keeps `Inv2`. -/
theorem Inv2.frame {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups)
    (hlive : live s'.lookups = live s.lookups) (hnow : s'.now = s.now)
    (hq : QKeep tr s s')
    (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  refine inv2_frame h (.dns .lookups :: .dns .output :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_)
  cases f with
  | slots => exact hsl
  | queries =>
    intro ys hys hh route id q opt hm
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hlive]
    exact h.queries xs hxs hh route id q opt (mem_filter_query hf hm rfl)
  | backoff =>
    intro ys hys hh d
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ hh d hf, hnow]
    exact h.backoff xs hxs hh d
  | armed =>
    intro ys hys p hp j hj hjc t0 ht0
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow] at ht0
    rw [hlive] at hp
    exact h.armed xs hxs p hp j hj hjc t0 ht0
  | counted =>
    intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.counted xs hxs p hp j hj hjc
  | strays =>
    intro ys hys p hp d hd
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.strays xs hxs p hp d hd
  | capped =>
    intro ys hys hh d hnl
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow, hcfg]
    rw [hlive] at hnl
    exact h.capped xs hxs hh d hnl
  | worked =>
    intro ys hys p hp
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [workOf_filter tr xs ys _ hf, hcfg]
    rw [hlive] at hp
    exact h.worked xs hxs p hp
  | workCap =>
    intro ys hys hh hnl
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [workOf_filter tr xs ys _ hf, hcfg]
    rw [hlive] at hnl
    exact h.workCap xs hxs hh hnl
  | countedGe =>
    intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.countedGe xs hxs p hp j hj hjc
  | optOk =>
    intro ys hys p hp hreq
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hlive] at hp
    obtain ⟨h1, h2⟩ := h.optOk xs hxs p hp hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (mem_filter_query hf hm rfl)⟩
  | fails =>
    intro ys hys hh why hm
    obtain ⟨xs, hxs, -, hfl⟩ := hq ys hys
    rcases hfl hh why hm with hm | hr
    · rw [hcfg, hnow]; exact h.fails xs hxs hh why hm
    · exact hr
  | tcpGe =>
    intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hqt, countP_qTcp_filter xs ys _ _ _ hf]
    rw [hlive] at hp
    exact h.tcpGe xs hxs p hp j hj hjc
  | _ => simp [Inv2Fld.Touched, Inv2Fld.reads, Inv2Part.unread] at hf

theorem sendCount_le_append (es fs : List BEv) : sendCount es ≤ sendCount (es ++ fs) := by
  rw [sendCount_append]; omega

/-- A live lookup's queries to any one endpoint are within `retry_limit`. -/
theorem Inv2.live_capped {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (xs : List Queued) (hxs : QueueProofs.Holds s.output xs)
    (p : Pending S A) (hp : p ∈ live s.lookups) (d : Dns.Endpoint) :
    sendCount (recordOfServer tr xs s.now.val p.request.handle d) ≤ s.config.retry_limit.val := by
  by_cases hd : ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ serverOf p.request j hj = d
  · obtain ⟨j, hj, hjc, rfl⟩ := hd
    exact Nat.le_trans (h.counted xs hxs p hp j hj hjc) (h.sendsCap p hp j hj hjc)
  · rw [h.strays xs hxs p hp d (fun j hj hjc he => hd ⟨j, hj, hjc, he⟩)]
    exact Nat.zero_le _

/-- Rows that differ only in what `Inv2` does not read. -/
structure SameRow (p p' : Pending S A) : Prop where
  request : p'.request = p.request
  current : p'.current = p.current
  server_next : p'.server_next = p.server_next
  udp_sends : p'.udp_sends = p.udp_sends
  remaining_le : p'.remaining.val ≤ p.remaining.val

theorem set_mem_same {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) (l : List α) (j : Nat)
    (v : α) (hv : ∀ x, l[j]? = some x → R x v) :
    (∀ y ∈ l.set j v, ∃ x ∈ l, R x y) ∧ (∀ x ∈ l, ∃ y ∈ l.set j v, R x y) := by
  constructor
  · intro y hy
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_set] at he
    split at he
    · rename_i hij
      subst hij
      have hjl : j < l.length := by simpa using hi
      exact ⟨l[j], List.getElem_mem hjl, he ▸ hv _ (List.getElem?_eq_getElem hjl)⟩
    · exact ⟨y, he ▸ List.getElem_mem _, hrefl y⟩
  · intro x hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = j
    · subst hij
      exact ⟨v, List.mem_set (by simpa using hi) v, hv x (by rw [List.getElem?_eq_getElem hi, he])⟩
    · refine ⟨x, ?_, hrefl x⟩
      rw [← he]
      have : (l.set j v)[i]'(by simpa using hi) = l[i] := by
        rw [List.getElem_set]; simp [Ne.symm hij]
      rw [← this]
      exact List.getElem_mem _

/-- What a rewritten row keeps of what `Inv2` reads beyond `SameRow`: its
facts (`RowGood`), and, while a query is queued, its transport and a next
time that moves back only for a lookup with a TCP transmission. -/
def RowKeeps (tr : List (LEv S)) (s : Dns L S A C Q P X)
    (p p' : Pending S A) : Prop :=
  (RowGood s.config (lifeOf tr p.request.handle) p → RowGood s.config (lifeOf tr p.request.handle) p') ∧
  p'.tcp_sends = p.tcp_sends

/-- A rewritten row with the same request, servers' marks, preference,
transport, send counts and extension, and no new transmission. -/
structure Keep (p p' : Pending S A) : Prop where
  request : p'.request = p.request
  removed : p'.removed = p.removed
  preferred : p'.preferred = p.preferred
  tcp : p'.tcp = p.tcp
  tcp_sends : p'.tcp_sends = p.tcp_sends
  udp_sends : p'.udp_sends = p.udp_sends
  edns : p'.edns = p.edns
  attempts_sub : ∀ a ∈ attList p', a ∈ attList p

theorem Keep.of {p p' : Pending S A} (h0 : p'.request = p.request := by rfl)
    (h1 : p'.removed = p.removed := by rfl) (h2 : p'.preferred = p.preferred := by rfl)
    (h3 : p'.tcp = p.tcp := by rfl) (h4 : p'.tcp_sends = p.tcp_sends := by rfl)
    (h5 : p'.udp_sends = p.udp_sends := by rfl) (h6 : p'.edns = p.edns := by rfl)
    (h7 : ∀ a ∈ attList p', a ∈ attList p := by intro a ha; exact ha) : Keep p p' :=
  { request := h0, removed := h1, preferred := h2, tcp := h3,
    tcp_sends := h4, udp_sends := h5, edns := h6, attempts_sub := h7 }

theorem RowGood.keep {c : Config P X} {life : List (LEv S)} {p p' : Pending S A}
    (hk : Keep p p') (hg : RowGood c life p) : RowGood c life p' := by
  have hrb : ∀ j, RemovedBit p' j ↔ RemovedBit p j := fun j => by simp [RemovedBit, hk.removed]
  have hsa : ∀ j t, sentAt p' j t = sentAt p j t := fun j t => by simp [sentAt, hk.tcp_sends, hk.udp_sends]
  refine {
    removedOk := fun j hj hjc hr => ?_
    unreach := fun j hj hjc hu => ?_
    pref := fun k hk' => ?_
    udpOnly := fun ht a ha => hg.udpOnly (hk.tcp ▸ ht) a (hk.attempts_sub a ha)
    attServers := fun a ha loc rem hr => by rw [hk.request]; exact hg.attServers a (hk.attempts_sub a ha) loc rem hr
    required := fun hr => by rw [hk.edns]; exact hg.required (hk.request ▸ hr)
    asked := fun he => by rw [hk.request]; exact hg.asked (hk.edns ▸ he)
    cntPos := by rw [hk.request]; exact hg.cntPos
  }
  · rw [hk.request] at hjc ⊢; exact hg.removedOk j hj hjc ((hrb j).mp hr)
  · rw [hk.request] at hjc hu; exact (hrb j).mpr (hg.unreach j hj hjc hu)
  · rw [hk.preferred] at hk'
    obtain ⟨a1, a2, a3⟩ := hg.pref k hk'
    exact ⟨by rw [hk.request]; exact a1, fun hb => a2 ((hrb _).mp hb), by rw [hsa, hk.tcp]; exact a3⟩

theorem RowGood.life {c : Config P X} {life life' : List (LEv S)} {p : Pending S A}
    (hl : ∀ e ∈ life, e ∈ life') (hg : RowGood c life p) : RowGood c life' p := by
  refine { hg with removedOk := fun j hj hjc hr => ?_ }
  rcases hg.removedOk j hj hjc hr with hu | ⟨t, fs, hm, ⟨h1, h2⟩⟩
  · exact Or.inl hu
  · exact Or.inr ⟨t, fs, hl _ hm, ⟨h1, h2⟩⟩

theorem RowKeeps.of_keep {tr : List (LEv S)} {s : Dns L S A C Q P X}
    {p p' : Pending S A} (hk : Keep p p') : RowKeeps tr s p p' :=
  ⟨RowGood.keep hk, hk.tcp_sends⟩

/-- One live row replaced by one that keeps what `Inv2` reads keeps `Inv2`. -/
theorem Inv2.setRow {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups) (j : Nat)
    (p' : Pending S A) (hp : ∀ p, (live s.lookups)[j]? = some p → SameRow p p' ∧ RowKeeps tr s p p')
    (hlive : live s'.lookups = (live s.lookups).set j p') (hnow : s'.now = s.now)
    (hq : s'.output = s.output) (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  have hrefl : ∀ x : Pending S A, SameRow x x := fun x => {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }
  obtain ⟨hto, hfrom⟩ := set_mem_same hrefl (live s.lookups) j p' (fun p hp' => (hp p hp').1)
  -- the rows of `s'`: the replaced one, or an old one unchanged
  have hto2 : ∀ y ∈ live s'.lookups, (∃ x, (live s.lookups)[j]? = some x ∧ y = p') ∨ y ∈ live s.lookups := by
    intro y hy
    rw [hlive] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact Or.inr hy
    · by_cases hjl : j < (live s.lookups).length
      · exact Or.inl ⟨_, List.getElem?_eq_getElem hjl, rfl⟩
      · right
        rw [List.set_eq_of_length_le (by omega)] at hy
        exact hy
  refine inv2_frame h (.dns .lookups :: .live :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_)
  cases f with
  | slots => exact hsl
  | handles =>
    dsimp only [Inv2Fld.holds]
    have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      rw [hlive]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
      split
      · rename_i hij
        subst hij
        cases hj : (live s.lookups)[j]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hj
          simp [show ¬ (j < (live s.lookups).length) by omega]
        | some x =>
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          simp [hjl, (hp x hj).1.1]
      · rfl
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  | begun =>
    intro y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request]; exact h.begun x hx
  | servers =>
    intro y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request]; exact h.servers x hx
  | queries =>
    intro xs hxs hh route id q opt hm
    obtain ⟨x, hx, hxh, _hr1⟩ := h.queries xs (hq ▸ hxs) hh route id q opt hm; obtain ⟨hxq, hxr⟩ := _hr1
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    refine ⟨y, hlive ▸ hy, by rw [hr.request]; exact hxh, ⟨?_, ?_⟩⟩
    · rw [hxq]; unfold questionOf; rw [hr.request, hr.current]
    · intro loc rem he
      obtain ⟨j, hj, hjc, hje⟩ := hxr loc rem he
      exact ⟨j, hj, by rw [hr.request]; exact hjc, by rw [hr.request]; exact hje⟩
  | armed =>
    intro xs hxs y hy j hj hjc t0 ht0
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request] at ht0
    have := h.armed xs (hq ▸ hxs) x hx j hj hc t0 ht0
    simp only [hr.server_next]; exact this
  | counted =>
    intro xs hxs y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request]
    have := h.counted xs (hq ▸ hxs) x hx j hj hc
    simp only [hr.udp_sends]; exact this
  | strays =>
    intro xs hxs y hy d hd
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hnow, hr.request]
    exact h.strays xs (hq ▸ hxs) x hx d (by rw [← hr.request]; exact hd)
  | sendsCap =>
    intro y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hcfg]
    have := h.sendsCap x hx j hj hc
    simp only [hr.udp_sends]; exact this
  | capped =>
    intro xs hxs hh d hnl
    rw [hnow, hcfg]
    refine h.capped xs (hq ▸ hxs) hh d (fun x hx => ?_)
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    have := hnl y (hlive ▸ hy)
    rwa [hr.request] at this
  | worked =>
    intro xs hxs y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hcfg, hr.request]
    have := h.worked xs (hq ▸ hxs) x hx
    have := hr.remaining_le
    omega
  | workCap =>
    intro xs hxs hh hnl
    rw [hcfg]
    refine h.workCap xs (hq ▸ hxs) hh (fun x hx => ?_)
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    have := hnl y (hlive ▸ hy)
    rwa [hr.request] at this
  | rowsGood =>
    intro y hy
    rw [hcfg]
    rcases hto2 y hy with ⟨x, hx, rfl⟩ | hy'
    · obtain ⟨hs, hk⟩ := hp x hx
      have := hk.1 (h.rowsGood x (List.mem_of_getElem? hx))
      rw [hs.1]; exact this
    · exact h.rowsGood y hy'
  | countedGe =>
    intro xs hxs y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request]
    have := h.countedGe xs (hq ▸ hxs) x hx j hj hc
    simp only [hr.udp_sends]; exact this
  | optOk =>
    intro xs hxs y hy hreq
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request] at hreq ⊢
    exact h.optOk xs (hq ▸ hxs) x hx hreq
  | tcpGe =>
    intro xs hxs y hy j hj hjc
    rw [hqt]
    rcases hto2 y hy with ⟨x, hx, hyx⟩ | hy'
    · rw [hyx] at hjc ⊢
      obtain ⟨hs, hk⟩ := hp x hx
      have hc : j < cntOf x.request := by rw [← hs.1]; exact hjc
      have := h.tcpGe xs (hq ▸ hxs) x (List.mem_of_getElem? hx) j hj hc
      rw [show serverOf p'.request j hj = serverOf x.request j hj by unfold serverOf; rw [hs.1], hs.1]
      simp only [hk.2]; exact this
    · exact h.tcpGe xs (hq ▸ hxs) y hy' j hj hjc
  | _ => simp [Inv2Fld.Touched, Inv2Fld.reads, Inv2Part.unread] at hf

end DnsResolverLog
