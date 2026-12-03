import DnsResolverTick

/-! # The invariant through every call

`step_contract`: every call of `Dns::step` (`engines/dns/src/lib.rs`) from a
state that keeps `Inv` keeps it, with the draw the call hands over added to
the draws, and returns only an output `RunOk` allows (`OutOk`).
`take_reply_contract`: so does every call of `Dns::take_reply`
(`engines/dns/src/reply.rs`), which returns no output. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- An output `RunOk` allows: what `QueuedOk` says of the queued one. -/
def OutOk {P X : Usize} (cfg : Config P X) (d : List (U16 × U16)) : Output → Prop
  | .Query _ route id question opt => QueryOk cfg d route id question opt
  | .Failed _ why => why ≠ .NoData ∧ why ≠ .NameError
  | .Connect _ _ => True
  | .Close _ => True

/-- The entropy draw an input hands over, if any. -/
def drawsOf {S : Usize} : Input S → List (U16 × U16)
  | .Entropy id port _ => [(id, port)]
  | _ => []

/-! ## A new lookup -/

/-- RFC 1035 2.3.4, 4.2.1: a request `lookup::valid` accepts asks a valid
name and no zone transfer. -/
theorem valid_row {S : Usize} (req : Lookup S) (hv : lookup.valid req = ok true) :
    NameOk req.question.name ∧ req.question.qtype.val ≠ 252 := by
  obtain ⟨hn, hax, -, -⟩ := DnsEngineRetry.lookup_valid_rfc req hv
  refine ⟨hn, fun h252 => ?_⟩
  have := hax ⟨Dns.decodeHeader [], [⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩],
      [], [], []⟩ ⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩ rfl rfl
  exact this ⟨_, List.mem_singleton_self _, by simpa [Dns.RRType.axfr] using h252⟩ rfl

theorem take_free_rows {T : Type} {N : Usize} (inst : core.marker.Copy T) (s : slots.Slots T N) :
    Ok (slots.Slots.take_free inst s) (fun s' => s'.rows = s.rows) := by
  intro s' h
  unfold slots.Slots.take_free at h
  split at h
  · ok_simp h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  · rw [ok_eq_ok] at h; subst h; rfl

theorem begin_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (hv : lookup.valid req = ok true) (h : Inv cfg d s) :
    Ok (Dns.begin s req) (Inv cfg d) := by
  intro s' h'
  unfold Dns.begin at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨unr, -, p, back, hmut, p1, hp1, sl, hsl, i, -, i1, -, i2, -, i3, -, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hn, hq⟩ := valid_row req hv
    have hrow : RowOk cfg p1 := by
      unfold lookup.begin at hp1
      ok_simp hp1
      obtain ⟨em, edns, -, rfl⟩ := hp1
      refine ⟨rfl, hn, hq, ?_, ?_, fun j => ⟨⟨?_, ?_⟩, fun hj => ⟨?_, ?_⟩⟩⟩
      · simp only
        rw [h.config]
      · simp only; rw [h.config]; simp
      all_goals simp [recordOf, sendsIn]
    have hrows := take_free_rows _ _ sl hsl
    exact h.rows' rfl rfl (by rw [hrows]; exact rowsOk_set h.rows slot hrow) rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem admit_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.admit s req) (Inv cfg d) := by
  intro s' h'
  unfold Dns.admit at h'
  ok_simp h'
  obtain ⟨b, hb, h'⟩ := h'
  split at h'
  · split at h'
    · exact enqueue_inv _ (Queued.Failed req.handle .Timeout) h timeout_ok s' h'
    · rename_i hbt _
      subst hbt
      exact begin_inv s req hb h s' h'
  · exact enqueue_inv _ (Queued.Failed req.handle .BadRequest) h
      (by constructor <;> intro h <;> cases h) s' h'

theorem lookup_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.lookup s req) (fun r => Inv cfg d r.2 ∧ ∀ x, r.1 = some x → OutOk cfg d x) := by
  intro r h'
  unfold Dns.lookup at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, fun x hx => by cases hx⟩
  · ok_simp h'
    obtain ⟨b1, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact ⟨admit_inv s req h s1 hs1, fun x hx => by cases hx⟩
    · rw [ok_eq_ok] at h'; subst h'
      refine ⟨h, fun x hx => ?_⟩
      simp only [Option.some.injEq] at hx
      subst hx
      constructor <;> intro h <;> cases h

/-! ## Connections -/

theorem remove_opening_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (Dns.remove_opening s loc remote) (Inv cfg d) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl rfl

theorem established_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (c : Connection) (h : Inv cfg d s) :
    Ok (Dns.established s c) (Inv cfg d) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  obtain ⟨i, a, -, h'⟩ := h'
  refine remove_opening_inv _ _ _ ?_ s' h'
  exact h.same rfl rfl rfl rfl

theorem lose_same {S A : Usize} (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameKey p) := by
  intro p' h
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem lose_count {S A : Usize} (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameCount p) := by
  intro p' h
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem lose_all_loop_rows {L S A P X : Usize} {cfg : Config P X} (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsOk cfg sl.rows → RowsOk cfg r.1) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ sl at_, Ok (f sl at_) (fun r => RowsOk cfg sl.rows → RowsOk cfg r.1))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsOk cfg sl.rows → RowsOk cfg r.1)
  · intro f ih sl at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, -, h⟩ := h
      refine ih _ at1 r h ?_
      show RowsOk cfg a
      split at ha
      · ok_simp ha
        obtain ⟨i, -, slot, -, ha⟩ := ha
        split at ha
        · ok_simp ha
          obtain ⟨p, back, hmut, p1, hp1, rfl⟩ := ha
          obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
          exact rowsOk_set hs slot (rowOk_of_same (rowsOk_get hs slot hsl) (lose_same _ _ _ p1 hp1)
            (lose_count _ _ _ p1 hp1))
        · rw [ok_eq_ok] at ha; subst ha; exact hs
      · rw [ok_eq_ok] at ha; subst ha; exact hs
    · rw [ok_eq_ok] at h; subst h; exact hs

/-! ## A TCP send that never went out (`release_unsent`) -/

theorem getElem_of_set_eq {α : Type _} {l l' : List α} {i : Nat} {x : α} (h : l' = l.set i x)
    (k : Nat) (hk : k < l'.length) (hk' : k < l.length) :
    l'[k] = if i = k then x else l[k] := by
  subst h; rw [List.getElem_set]

theorem usize_pred {x z : Usize} (h : x - 1#usize = ok z) : z.val + 1 = x.val := by
  have := UScalar.sub_equiv x 1#usize
  rw [h] at this
  simp at this
  omega

/-- Whether entry `k` of a record is a TCP send to `server`. -/
def TcpTo {A : Usize} (a : Array Sent A) (server : Nat) (k : Nat) : Prop :=
  ∃ hk : k < A.val, (a.val[k]'(by rw [a.property]; exact hk)).tcp = true ∧
    (a.val[k]'(by rw [a.property]; exact hk)).server.val = server

/-- What `unsend_loop0` from `at_` finds: the found entry kept once found, a
TCP send to `server` when it found one, and none below `at_` when not. -/
def U0 {A : Usize} (a : Array Sent A) (server count found at_ r : Usize) : Prop :=
  at_.val ≤ count.val →
    (found ≠ count → r = found) ∧
    (found = count → r.val < count.val → TcpTo a server.val r.val) ∧
    (found = count → ¬ r.val < count.val → ∀ k, k < at_.val → ¬ TcpTo a server.val k)

theorem unsend_loop0_spec {A : Usize} (a : Array Sent A) (server count : Usize) :
    ∀ (found at_ : Usize), Ok (lookup.unsend_loop0 a server count found at_)
      (U0 a server count found at_) := by
  apply lookup.unsend_loop0.fixpoint_induct a server count
    (motive := fun f => ∀ found at_, Ok (f found at_) (U0 a server count found at_))
  · exact Ok.admissible2 (U0 a server count)
  · intro f ih found at_ r h hle
    dsimp only at h
    split at h
    · rename_i hpos
      ok_simp h
      obtain ⟨at1, hat1, h⟩ := h
      have ha1 := usize_pred hat1
      have hle1 : at1.val ≤ count.val := by omega
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hA, hfc⟩ := hc
        ok_simp h
        obtain ⟨sent, hsent, i, hi, h⟩ := h
        obtain ⟨hsA, rfl⟩ := arr_index _ _ _ hsent
        split at h
        · rename_i hm
          have hne : at1 ≠ count := by intro he; rw [he] at ha1; omega
          obtain ⟨h1, -, -⟩ := ih at1 at1 r h hle1
          have hr := h1 hne
          subst hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          refine ⟨fun hn => absurd hfc hn, fun _ _ => ⟨hsA, hm.1, ?_⟩,
            fun _ hrc => absurd (by scalar_tac) hrc⟩
          have := hm.2
          simp only [lift, ok_eq_ok] at hi
          subst hi
          rw [← this]
          scalar_tac
        · rename_i hm
          obtain ⟨h1, h2, h3⟩ := ih found at1 r h hle1
          refine ⟨h1, h2, fun hf hr k hk => ?_⟩
          by_cases hk1 : k < at1.val
          · exact h3 hf hr k hk1
          · have hk' : k = at1.val := by omega
            subst hk'
            rintro ⟨hkA, ht, hs⟩
            apply hm
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨ht, ?_⟩
            simp only [lift, ok_eq_ok] at hi
            subst hi
            apply UScalar.eq_of_val_eq
            rw [← hs]
            scalar_tac
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := ih found at1 r h hle1
        refine ⟨h1, h2, fun hf hr k hk => ?_⟩
        by_cases hk1 : k < at1.val
        · exact h3 hf hr k hk1
        · have hk' : k = at1.val := by omega
          subst hk'
          rintro ⟨hkA, -, -⟩
          apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by scalar_tac, hf⟩
    · rename_i hz
      rw [ok_eq_ok] at h; subst h
      refine ⟨fun _ => rfl, fun hf hr => by rw [hf] at hr; exact absurd hr (lt_irrefl _), ?_⟩
      intro _ _ k hk
      have : at_.val = 0 := by scalar_tac
      omega

/-- What `unsend_loop1` from `i` leaves: the entries below `i` as they were,
and each entry from `i` to the end the one after it. -/
def U1 {A : Usize} (count : Usize) (a : Array Sent A) (i : Usize) (r : Array Sent A) : Prop :=
  count.val ≤ A.val →
    (∀ k (hk : k < A.val), k < i.val → r.val[k]'(by rw [r.property]; exact hk) =
      a.val[k]'(by rw [a.property]; exact hk)) ∧
    (∀ k (hk : k + 1 < A.val), i.val ≤ k → k + 1 < count.val →
      r.val[k]'(by rw [r.property]; omega) = a.val[k + 1]'(by rw [a.property]; exact hk))

theorem unsend_loop1_spec {A : Usize} (count : Usize) :
    ∀ (a : Array Sent A) (i : Usize), Ok (lookup.unsend_loop1 a count i) (U1 count a i) := by
  apply lookup.unsend_loop1.fixpoint_induct count
    (motive := fun f => ∀ a i, Ok (f a i) (U1 count a i))
  · exact Ok.admissible2 (U1 count)
  · intro f ih a i r h hcA
    dsimp only at h
    ok_simp h
    obtain ⟨i1, hi1, h⟩ := h
    have hi1v := usize_succ hi1
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨a1, ha1, h⟩ := h
      have hiA : i1.val < A.val := by scalar_tac
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show i1 < A by scalar_tac))] at ha1
      ok_simp ha1
      obtain ⟨x, hx, ha1⟩ := ha1
      obtain ⟨hxA, rfl⟩ := arr_index _ _ _ hx
      have hiA' : i.val < A.val := by omega
      have hset := arr_update _ _ _ _ hiA' ha1
      obtain ⟨h1, h2⟩ := ih a1 i1 r h hcA
      have ha1k : ∀ k (hk : k < A.val), a1.val[k]'(by rw [a1.property]; exact hk) =
          if i.val = k then a.val[i1.val]'(by rw [a.property]; exact hiA)
          else a.val[k]'(by rw [a.property]; exact hk) := by
        intro k hk
        exact getElem_of_set_eq hset k _ _
      refine ⟨fun k hk hki => ?_, fun k hk hik hkc => ?_⟩
      · rw [h1 k hk (by omega), ha1k k hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · by_cases hke : k = i.val
        · subst hke
          rw [h1 _ (by omega) (by omega), ha1k _ (by omega), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          simp only [hi1v]
        · rw [h2 k hk (by omega) hkc, ha1k (k + 1) hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rename_i hge
      rw [ok_eq_ok] at h; subst h
      refine ⟨fun k hk _ => rfl, fun k hk hik hkc => ?_⟩
      exfalso
      have : ¬ (i1.val < count.val) := by scalar_tac
      omega

theorem sendsIn_eraseIdx (l : List Sent) (f : Nat) (hf : f < l.length) (j : Nat) (tcp : Bool) :
    sendsIn (l.eraseIdx f) j tcp + (if l[f].server.val = j ∧ l[f].tcp = tcp then 1 else 0) =
      sendsIn l j tcp := by
  have hl : l = l.take f ++ l[f] :: l.drop (f + 1) := by
    conv => lhs; rw [← List.take_append_drop f l]
    rw [List.drop_eq_getElem_cons hf]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [hl]
  unfold sendsIn
  simp only [List.filter_append, List.length_append, List.filter_cons]
  by_cases hc : l[f].server.val = j ∧ l[f].tcp = tcp
  · simp [hc]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have : ¬ ((l[f].server.val == j && l[f].tcp == tcp) = true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact hc
    simp only [this, Bool.false_eq_true, ↓reduceIte]; omega

/-- What `lookup::unsend` does to a row: nothing, or (for a server below `S`
with a TCP send recorded) its latest TCP send to that server leaves the
record and the server's TCP count goes down by one. -/
def Unsent {S A : Usize} (p p' : Pending S A) (server : Nat) : Prop :=
  (∃ sent sc ts, p' = { p with sent := sent, sent_count := sc, tcp_sends := ts }) ∧
  ∀ j (hj : j < S.val),
    (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (if j = server then (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
       else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val)

theorem unsend_row {S A P X : Usize} {cfg : Config P X} (p : Pending S A) (server : Usize)
    (hrow : RowOk cfg p) (hA : cfg.work_limit.val ≤ A.val) :
    Ok (lookup.unsend p server) (fun p' => RowOk cfg p' ∧ Unsent p p' server.val) := by
  intro p' h
  have hc := hrow.2.2.2.2
  have hscA : p.sent_count.val ≤ A.val := by have := hc.1; omega
  unfold lookup.unsend at h
  split at h
  · rename_i hge
    rw [ok_eq_ok] at h; subst h
    refine ⟨hrow, ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, fun j hj => ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac))]
  · rename_i hlt
    have hsS : server.val < S.val := by scalar_tac
    ok_simp h
    obtain ⟨found, hfound, i, hi, h⟩ := h
    obtain ⟨hiS, rfl⟩ := arr_index _ _ _ hi
    obtain ⟨-, hf2, hf3⟩ := unsend_loop0_spec p.sent server p.sent_count p.sent_count
      p.sent_count found hfound (le_refl _)
    have hcnt := (hc.2 server.val).2 hsS
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hfc, hpos⟩ := hcond
      ok_simp h
      obtain ⟨i1, hi1, a, ha, a1, ha1, i2, hi2, rfl⟩ := h
      have hi1v := u32_pred hi1
      have hi2v := usize_pred hi2
      have hav := arr_update _ _ _ _ hsS ha
      obtain ⟨hfA, hft, hfs⟩ := hf2 rfl (by scalar_tac)
      obtain ⟨hk1, hk2⟩ := unsend_loop1_spec p.sent_count p.sent found a1 ha1 hscA
      have hfc' : found.val < p.sent_count.val := by scalar_tac
      -- the new record is the old one without entry `found`
      have hrec : recordOf { p with sent := a1, sent_count := i2, tcp_sends := a } =
          (recordOf p).eraseIdx found.val := by
        unfold recordOf
        simp only
        apply List.ext_getElem
        · simp only [List.length_take, List.length_eraseIdx, a1.property, p.sent.property]
          split <;> omega
        · intro k hk1' hk2'
          simp only [List.length_take, a1.property] at hk1'
          rw [List.getElem_take, List.getElem_eraseIdx]
          split
          · rw [List.getElem_take]; exact hk1 k (by omega) (by omega)
          · rw [List.getElem_take]; exact hk2 k (by omega) (by omega) (by omega)
      have hflen : found.val < (recordOf p).length := by
        unfold recordOf; simp only [List.length_take, p.sent.property]; omega
      have hfe : (recordOf p)[found.val]'hflen = p.sent.val[found.val]'(by
          rw [p.sent.property]; exact hfA) := by
        simp only [recordOf, List.getElem_take]
      have hsd : ∀ j t, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j t +
          (if server.val = j ∧ true = t then 1 else 0) = sendsIn (recordOf p) j t := by
        intro j t
        rw [hrec, ← sendsIn_eraseIdx _ _ hflen j t, hfe, hft, hfs]
      have hts : ∀ j (hj : j < S.val), (a.val[j]'(by rw [a.property]; exact hj)).val =
          if j = server.val then
            (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
          else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val := by
        intro j hj
        simp only [hav, List.getElem_set]
        split
        · rename_i he; subst he; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; omega
        · rename_i he; rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm he))]
      have hF : ∀ j, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j false =
          sendsIn (recordOf p) j false := fun j => by have := hsd j false; simpa using this
      have hT : ∀ j, sendsIn (recordOf { p with sent := a1, sent_count := i2, tcp_sends := a }) j true +
          (if server.val = j then 1 else 0) = sendsIn (recordOf p) j true :=
        fun j => by have := hsd j true; simpa using this
      obtain ⟨r1, r2, r3, r4, ⟨hw, hj⟩⟩ := hrow
      refine ⟨⟨r1, r2, r3, r4, ⟨by simp only; omega, fun j => ⟨⟨?_, ?_⟩, fun hjS => ⟨?_, ?_⟩⟩⟩⟩,
        ⟨a1, i2, a, rfl⟩, fun j hjS => hts j hjS⟩
      · rw [hF j]; exact (hj j).1.1
      · have := hT j; have := (hj j).1.2; omega
      · rw [hF j]; exact ((hj j).2 hjS).1
      · show _ = (a.val[j]'(by rw [a.property]; exact hjS)).val
        rw [hts j hjS]
        have h1 := hT j; have h2 := ((hj j).2 hjS).2
        by_cases he : j = server.val
        · subst he; simp only [↓reduceIte] at h1 ⊢; omega
        · simp only [Ne.symm he, he, ↓reduceIte] at h1 ⊢; omega
    · rename_i hcond
      rw [ok_eq_ok] at h; subst h
      refine ⟨hrow, ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, fun j hj => ?_⟩
      split
      · rename_i he; subst he
        have h0 : (p.tcp_sends.val[server.val]'(by rw [p.tcp_sends.property]; exact hiS)).val = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or] at hcond
          rcases hcond with hfc | hz
          · have hnone := hf3 rfl (by scalar_tac)
            rw [← hcnt.2]
            unfold sendsIn recordOf
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
            simp only [List.length_take, p.sent.property] at hk
            have hkA : k < A.val := by omega
            rw [List.getElem_take]
            simp only [Bool.and_eq_true, beq_iff_eq]
            rintro ⟨hs, ht⟩
            exact hnone k (by omega) ⟨hkA, ht, hs⟩
          · scalar_tac
        omega
      · rfl

/-- The handle of a TCP query on connection `key`. -/
def onKey (key : U64) : Queued → Option U64
  | .Query h (.Tcp k) _ _ _ => if k = key then some h else none
  | _ => none

theorem tcp_query_on_eq (x : Queued) (key : U64) : Queued.tcp_query_on x key = ok (onKey key x) := by
  cases x with
  | Query h r id q opt =>
    cases r with
    | Udp l rm => unfold Queued.tcp_query_on Route.is_tcp onKey; simp
    | Tcp k =>
      unfold Queued.tcp_query_on Route.is_tcp onKey
      by_cases hk : k = key <;> simp [hk]
  | _ => rfl

/-- `Dns::unsend` writes only the lookups. -/
theorem unsend_lookups {L S A C Q P X : Usize} (t t' : Dns L S A C Q P X) (h : U64) (remote : Endpoint)
    (ht : Dns.unsend t h remote = ok t') : t' = { t with lookups := t'.lookups } := by
  unfold Dns.unsend at ht
  ok_simp ht
  obtain ⟨at_, -, ht⟩ := ht
  split at ht
  · ok_simp ht
    obtain ⟨slot, -, ht⟩ := ht
    split at ht
    · ok_simp ht
      obtain ⟨p, -, sv, -, p1, back, -, p2, -, rfl⟩ := ht
      rfl
    · rw [ok_eq_ok] at ht; subst ht; rfl
  · rw [ok_eq_ok] at ht; subst ht; rfl

/-- One queued output through `release_unsent`: a TCP query on `key` gives its
lookup back the send (`Dns::unsend`), anything else changes nothing. -/
def Unsend1 {L S A C Q P X : Usize} (key : U64) (remote : Endpoint)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L) : Prop :=
  match onKey key x with
  | none => sl' = sl
  | some h => ∃ t t' : Dns L S A C Q P X, t.lookups = sl ∧ Dns.unsend t h remote = ok t' ∧
      t'.lookups = sl'

/-- The queued outputs `xs` through `release_unsent`, in order. -/
def Unsends {L S A C Q P X : Usize} (key : U64) (remote : Endpoint) :
    slots.Slots (Pending S A) L → List Queued → slots.Slots (Pending S A) L → Prop
  | sl, [], sl' => sl' = sl
  | sl, x :: xs, sl' => ∃ sl1, Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1 ∧ Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl1 xs sl'

theorem drop_take_succ {α : Type _} (x : α) (rest : List α) (n : Nat) (hn : n ≤ rest.length) :
    (rest ++ [x]).drop n ++ (rest ++ [x]).take n = (x :: rest).drop (n + 1) ++ (x :: rest).take (n + 1) := by
  rw [List.drop_append_of_le_length hn, List.take_append_of_le_length hn]
  simp

/-- `release_unsent_loop`: the queue goes round `left` places, each output
taken through `Unsend1`; nothing else changes. -/
theorem release_unsent_loop_spec {L S A C Q P X : Usize} (key : U64) (remote : Endpoint) :
    ∀ (n : Nat) (i : U64) (i1 i2 : Usize) (i3 : U64) (o : Option Draw) (o1 : Option U64)
      (q : fictionet_core.queue.Queue Queued Q) (c : Config P X)
      (sl : slots.Slots (Pending S A) L) (s1 : slots.Slots Rtt 1024#usize) (a : Array Connection C)
      (a1 : Array Open C) (left : Usize), left.val = n →
      ∀ xs, QueueProofs.Holds q xs → n ≤ xs.length → ∀ r,
        Dns.release_unsent_loop i i1 i2 i3 o o1 q c sl s1 a a1 key remote left = ok r →
        ∃ q' sl', r = (i, i1, i2, i3, o, o1, q', c, sl', s1, a, a1) ∧
          QueueProofs.Holds q' (xs.drop n ++ xs.take n) ∧ Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl (xs.take n) sl' := by
  intro n
  induction n with
  | zero =>
    intro i i1 i2 i3 o o1 q c sl s1 a a1 left hl xs hxs _ r h
    unfold Dns.release_unsent_loop at h
    have : ¬ (left > 0#usize) := by scalar_tac
    simp only [this, ↓reduceIte, ok_eq_ok] at h
    subst h
    exact ⟨q, sl, rfl, by simpa using hxs, rfl⟩
  | succ n ih =>
    intro i i1 i2 i3 o o1 q c sl s1 a a1 left hl xs hxs hn r h
    unfold Dns.release_unsent_loop at h
    have hpos : left > 0#usize := by scalar_tac
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨q1, hpop, hq1⟩ := QueueProofs.pop_spec q xs hxs
    ok_simp h
    obtain ⟨o2, q1x, hpop', h⟩ := h
    rw [hpop, ok_eq_ok, Prod.mk.injEq] at hpop'
    obtain ⟨rfl, rfl⟩ := hpop'
    cases xs with
    | nil => simp at hn
    | cons x rest =>
      simp only [List.head?_cons, List.tail_cons] at h hq1
      obtain ⟨i4, i5, i6, i7, o3, o4, q2, c1, s2, s3, a2, a3, hstep, h⟩ := h
      rw [tcp_query_on_eq] at hstep
      ok_simp hstep
      obtain ⟨o5, ho5, self, hself, r3, q3, hpush, hstep⟩ := hstep
      subst ho5
      have hlen : rest.length < Q.val := by have := hxs.2.1; simp at this; omega
      obtain ⟨res, q3', hpush', hcase⟩ := QueueProofs.push_spec q1 rest hq1 x
      -- the state after the item: the lookups `Unsend1` gives, nothing else changed
      obtain ⟨sl1, hsl1, rfl⟩ : ∃ sl1, Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1 ∧
          self = Dns.mk i i1 i2 i3 o o1 q1 c sl1 s1 a a1 := by
        unfold Unsend1
        cases hk : onKey key x with
        | none =>
          rw [hk] at hself; rw [ok_eq_ok] at hself
          exact ⟨sl, rfl, hself.symm⟩
        | some hh =>
          rw [hk] at hself
          have he := unsend_lookups _ _ hh remote hself
          exact ⟨self.lookups, ⟨_, _, rfl, hself, rfl⟩, by rw [he]⟩
      simp only at hpush hstep
      rw [hpush', ok_eq_ok, Prod.mk.injEq] at hpush
      obtain ⟨-, rfl⟩ := hpush
      have hq3 : QueueProofs.Holds q3' (rest ++ [x]) := by
        rcases hcase with ⟨-, -, h3⟩ | ⟨h3, -, -⟩
        · exact h3
        · omega
      simp only [Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hstep
      obtain ⟨left1, hleft1, h⟩ := h
      have hl1 : left1.val = n := by have := usize_pred hleft1; omega
      obtain ⟨q', sl', hr, hq', hus⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ left1 hl1 (rest ++ [x]) hq3
        (by simp at hn ⊢; omega) r h
      refine ⟨q', sl', hr, ?_, ⟨sl1, hsl1, ?_⟩⟩
      · rw [← drop_take_succ x rest n (by simp at hn; omega)]; exact hq'
      · rw [List.take_append_of_le_length (by simp at hn; omega)] at hus
        exact hus

/-- `release_unsent`: the queue holds what it held, and the lookups are the
ones its queued outputs give through `Unsend1`, from the connection's remote
end; with no such connection nothing changes. -/
theorem release_unsent_spec {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (key : U64)
    (xs : List Queued) (hxs : QueueProofs.Holds s.output xs) (s' : Dns L S A C Q P X)
    (h : Dns.release_unsent s key = ok s') :
    (reply.connection_remote s.connections s.connection_count key = ok none ∧ s' = s) ∨
    ∃ remote sl q, reply.connection_remote s.connections s.connection_count key =
      ok (some remote) ∧ s' = { s with lookups := sl, output := q } ∧ QueueProofs.Holds q xs ∧
      Unsends (C := C) (Q := Q) (P := P) (X := X) key remote s.lookups xs sl := by
  unfold Dns.release_unsent at h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => rw [ok_eq_ok] at h; exact Or.inl ⟨ho, h.symm⟩
  | some remote =>
    right
    ok_simp h
    obtain ⟨left, hleft, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hr, rfl⟩ := h
    have hlv : left.val = xs.length := by
      unfold fictionet_core.queue.Queue.impl.len at hleft
      rw [ok_eq_ok] at hleft; subst hleft; exact hxs.1
    obtain ⟨q', sl', he, hq', hus⟩ := release_unsent_loop_spec (C := C) key remote xs.length _ _ _ _ _
      _ _ _ _ _ _ _ left hlv xs hxs (le_refl _) _ hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨remote, _, _, ho, rfl, by simpa using hq', by simpa using hus⟩

/-- `Unsend1` keeps every row `RowOk` and the table's order and count. -/
theorem unsend1_rows {L S A C Q P X : Usize} {cfg : Config P X} (key : U64) (remote : Endpoint) (hA : cfg.work_limit.val ≤ A.val)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L)
    (h : Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl') (hr : RowsOk cfg sl.rows) :
    RowsOk cfg sl'.rows ∧ sl'.order = sl.order ∧ sl'.count = sl.count := by
  unfold Unsend1 at h
  split at h
  · subst h; exact ⟨hr, rfl, rfl⟩
  · obtain ⟨t0, t, rfl, ht, rfl⟩ := h
    unfold Dns.unsend at ht
    ok_simp ht
    obtain ⟨at_, -, ht⟩ := ht
    split at ht
    · ok_simp ht
      obtain ⟨slot, -, ht⟩ := ht
      split at ht
      · ok_simp ht
        obtain ⟨p, -, sv, -, p1, back, hmut, p2, hp2, rfl⟩ := ht
        obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        exact ⟨rowsOk_set hr slot (unsend_row _ sv (rowsOk_get hr slot hsL) hA p2 hp2).1, rfl, rfl⟩
      · rw [ok_eq_ok] at ht; subst ht; exact ⟨hr, rfl, rfl⟩
    · rw [ok_eq_ok] at ht; subst ht; exact ⟨hr, rfl, rfl⟩

theorem unsends_rows {L S A C Q P X : Usize} {cfg : Config P X} (key : U64) (remote : Endpoint) (hA : cfg.work_limit.val ≤ A.val) :
    ∀ (xs : List Queued) (sl sl' : slots.Slots (Pending S A) L), Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl xs sl' →
      RowsOk cfg sl.rows → RowsOk cfg sl'.rows ∧ sl'.order = sl.order ∧ sl'.count = sl.count := by
  intro xs
  induction xs with
  | nil => intro sl sl' h hr; unfold Unsends at h; subst h; exact ⟨hr, rfl, rfl⟩
  | cons x xs ih =>
    intro sl sl' h hr
    obtain ⟨sl1, h1, h2⟩ := h
    obtain ⟨r1, o1, c1⟩ := unsend1_rows (C := C) (Q := Q) key remote hA sl x sl1 h1 hr
    obtain ⟨r2, o2, c2⟩ := ih sl1 sl' h2 r1
    exact ⟨r2, o2.trans o1, c2.trans c1⟩

theorem release_unsent_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.release_unsent s key) (Inv cfg d) := by
  intro s' h'
  obtain ⟨xs, hxs, hall⟩ := h.queue
  rcases release_unsent_spec s key xs hxs s' h' with ⟨-, rfl⟩ | ⟨remote, sl, q, -, rfl, hq, hus⟩
  · exact h
  · exact ⟨h.config, h.cfgOk, ⟨xs, hq, hall⟩,
      (unsends_rows key remote h.dims.2 xs _ _ hus h.rows).1, h.draw, h.dims⟩


theorem lose_connection_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.lose_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨s1, hs1, i, a, -, q, hq, sl, hsl, rfl⟩ := h'
  have h1 := release_unsent_inv s key h s1 hs1
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, hl, rfl⟩ := hsl
  exact ⟨h1.config, h1.cfgOk, drop_where_good _ _ _ h1.queue q hq,
    lose_all_loop_rows key s1.now _ 0#usize _ hl h1.rows, h1.draw, h1.dims⟩

theorem abort_connection_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.abort_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, -, b1, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact enqueue_inv _ (Queued.Close key) (lose_connection_inv s key h s1 hs1) trivial s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## The caller's other inputs -/

theorem spend_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.spend s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrow := rowsOk_get h.rows slot hsl
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, -, rfl⟩ := h'
    refine h.row slot _ ?_ rfl rfl rfl rfl
    have hv := u32_pred hi
    exact rowOk_of_same hrow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, by simp only; omega⟩
  · rw [ok_eq_ok] at h'; subst h'
    exact h.row slot _ hrow rfl rfl rfl rfl

theorem reduce_udp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : Inv cfg d s) :
    Ok (Dns.reduce_udp s handle size) (Inv cfg d) := by
  intro s' h'
  unfold Dns.reduce_udp at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨slot, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨p, hp, allowed, hal, h'⟩ := h'
      split at h'
      · rename_i hallowed
        subst hallowed
        obtain ⟨hsl, rfl⟩ := rows_index _ _ _ hp
        have hrow := rowsOk_get h.rows slot hsl
        unfold lookup.reduce_allowed at hal
        rw [ok_eq_ok] at hal
        have hlt : size.val < (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsl)).udp_size.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hal
          scalar_tac
        unfold Dns.reduce_row at h'
        ok_simp h'
        obtain ⟨p1, back, hmut, h'⟩ := h'
        obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        refine spend_inv _ slot ?_ s' h'
        refine h.row slot _ ?_ rfl rfl rfl rfl
        obtain ⟨h1, h2, h3, h4, h5⟩ := hrow
        exact ⟨h1, h2, h3, by simp only; omega, h5⟩
      · rw [ok_eq_ok] at h'; subst h'; exact h
    · rw [ok_eq_ok] at h'; subst h'; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem remove_handle_loop_rows {L S A : Usize} (handle : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Ok (lookup.remove_handle_loop sl handle credits at_) (fun r => r.1 = sl.rows) := by
  apply lookup.remove_handle_loop.fixpoint_induct handle
    (motive := fun f => ∀ sl credits at_, Ok (f sl credits at_) (fun r => r.1 = sl.rows))
  · exact Ok.admissible3 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize × U64) (fun sl _ _ r => r.1 = sl.rows)
  · intro f ih sl credits at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨slot, -, c1, -, sl1, hsl1, at1, -, h⟩ := h
      rw [ih _ _ _ r h]
      exact remove_at_rows _ sl at_ sl1 hsl1
    · rw [ok_eq_ok] at h; subst h; rfl

theorem cancel_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (h : Inv cfg d s) :
    Ok (Dns.cancel s handle) (Inv cfg d) := by
  intro s' h'
  unfold Dns.cancel at h'
  ok_simp h'
  obtain ⟨credits, sl, hrh, h'⟩ := h'
  unfold lookup.remove_handle at hrh
  ok_simp hrh
  obtain ⟨at_, -, a, a1, i1, c, hl, hmk⟩ := hrh
  simp only [Prod.mk.injEq] at hmk
  obtain ⟨-, rfl⟩ := hmk
  have hrows : a = s.lookups.rows := remove_handle_loop_rows handle s.lookups 0#u64 at_ _ hl
  split at h'
  · ok_simp h'
    obtain ⟨i, -, q, hq, rfl⟩ := h'
    exact ⟨h.config, h.cfgOk, drop_where_good _ _ _ h.queue q hq,
      by simp only; rw [hrows]; exact h.rows, h.draw, h.dims⟩
  · ok_simp h'
    obtain ⟨q, hq, rfl⟩ := h'
    exact ⟨h.config, h.cfgOk, drop_where_good _ _ _ h.queue q hq,
      by simp only; rw [hrows]; exact h.rows, h.draw, h.dims⟩

/-! ## A reply -/

/-- `replied` writes only a row's `server_next`. -/
theorem replied_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (reply.Dns.replied s slot server) (Inv cfg d) := by
  intro s' h'
  unfold reply.Dns.replied at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, back, hmut, a, -, rfl⟩ := h'
    obtain ⟨hs, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hs) ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem restart_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.restart s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, rfl⟩ := h'
  have hi1 := clear_queries_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem retry_classic_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_classic s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_classic at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, h'⟩ := h'
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem retry_tcp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_tcp s slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_tcp at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, i, -, h'⟩ := h'
  obtain ⟨o, -, h'⟩ := h'
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem leave_round_same {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameKey p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem leave_round_count {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameCount p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem remove_server_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.remove_server s at_ slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.remove_server at h'
  ok_simp h'
  obtain ⟨p, -, b, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨tried, -, row, back, hmut, i, -, i1, -, row1, hrow1, row2, hrow2, h'⟩ := h'
    obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hk1 := leave_round_same _ server row1 hrow1
    have hc1 := leave_round_count _ server row1 hrow1
    have hk2 : SameKey row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl⟩)
    have hc2 : SameCount row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩)
    refine spend_inv _ slot ?_ s' h'
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hsl)
      ((SameKey.trans ⟨rfl, rfl, rfl⟩ hk1).trans (hk2.trans ⟨rfl, rfl, rfl⟩))
      ((SameCount.trans ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩ hc1).trans (hc2.trans ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩))
  · exact finish_inv s at_ _ h no_servers_ok s' h'

theorem consume_attempt_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (id : U16) (h : Inv cfg d s) :
    Ok (retry.Dns.consume_attempt s slot route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.consume_attempt at h'
  ok_simp h'
  obtain ⟨row, back, hmut, i, a, -, rfl⟩ := h'
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine h.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get h.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem server_fault_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16)
    (h : Inv cfg d s) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.server_fault at h'
  ok_simp h'
  obtain ⟨s1, hs1, h'⟩ := h'
  have hi1 := remove_server_inv s at_ slot server h s1 hs1
  split at h'
  · exact consume_attempt_inv s1 slot route id hi1 s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact hi1

theorem record_rtt_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : Inv cfg d s) :
    Ok (rtt.Dns.record_rtt s slot route) (Inv cfg d) := by
  intro s' h'
  unfold rtt.Dns.record_rtt at h'
  split at h'
  · ok_simp h'
    obtain ⟨o, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · unfold rtt.Dns.remember at h'
      ok_simp h'
      obtain ⟨sl, -, sl1, -, sl2, -, rfl⟩ := h'
      exact h.same rfl rfl rfl rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-- `Dns::take_reply` keeps the invariant. -/
theorem take_reply_inv {B : Type} {L S A C Q P X R : Usize} {cfg : Config P X}
    {d : List (U16 × U16)} (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) (msg : message.Message B R) (h : Inv cfg d s) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold reply.Dns.take_reply at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨slot, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨server, -, p, -, ha, -, h'⟩ := h'
      split at h'
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact finish_inv s at_ _ h truncated_ok s1 hs1
      · unfold reply.Dns.again_over_tcp at h'
        ok_simp h'
        obtain ⟨p1, -, i, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h truncated_ok s1 hs1
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact retry_tcp_inv s slot server h s1 hs1
      · unfold reply.Dns.again_classic at h'
        ok_simp h'
        obtain ⟨p1, -, b, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, s2, hs2, rfl⟩ := h'
          exact replied_inv s1 slot server (retry_classic_inv s slot h s1 hs1) s2 hs2
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h edns_unavailable_ok s1 hs1
      · ok_simp h'
        obtain ⟨i, -, s1, hs1, h'⟩ := h'
        have hi1 := server_fault_inv s at_ slot server route i h s1 hs1
        split at h' <;> (rw [ok_eq_ok] at h'; subst h'; exact hi1)
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact record_rtt_inv s slot route h s1 hs1

/-! ## One call of `Dns::step` -/

theorem entropy_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (dr : Draw) (h : Inv cfg d s) :
    Ok (Dns.entropy s dr) (Inv cfg (d ++ [(dr.id, dr.port)])) := by
  have hm : ∀ x ∈ d, x ∈ d ++ [(dr.id, dr.port)] := fun x hx => List.mem_append_left _ hx
  intro s' h'
  unfold Dns.entropy at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'
    have h2 := inv_mono hm h
    refine ⟨h2.config, h2.cfgOk, h2.queue, h2.rows, fun dr' hd => ?_, h2.dims⟩
    simp only [Option.some.injEq] at hd
    rw [← hd]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [ok_eq_ok] at h'; subst h'; exact inv_mono hm h

theorem outOk_of_queued {P X : Usize} {cfg : Config P X} {d : List (U16 × U16)} (x : Queued)
    (hx : QueuedOk cfg d x) : Ok (Queued.emit x) (OutOk cfg d) := by
  intro o h
  unfold Queued.emit at h
  cases x <;> (rw [ok_eq_ok] at h; subst h; exact hx)

/-- Every call of `Dns::step` keeps the invariant, with the draw it hands over,
and returns only an output `RunOk` allows. -/
theorem step_contract {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (input : Input S) (h : Inv cfg d s) :
    Ok (Dns.step s input) (fun r => Inv cfg (d ++ drawsOf input) r.2 ∧
      ∀ x, r.1 = some x → OutOk cfg d x) := by
  have hnil : ∀ {s' : Dns L S A C Q P X}, Inv cfg d s' → Inv cfg (d ++ []) s' := fun h => by
    rw [List.append_nil]; exact h
  intro r h'
  unfold Dns.step at h'
  cases input with
  | Lookup req =>
    obtain ⟨h1, h2⟩ := lookup_inv s req h r h'
    exact ⟨hnil h1, h2⟩
  | PartialRead _ =>
    rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | Established c =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (established_inv s c h s1 hs1), fun x hx => by cases hx⟩
  | Closed key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (lose_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ConnectFailed loc remote =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (remove_opening_inv s loc remote h s1 hs1), fun x hx => by cases hx⟩
  | AbortConnection key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (abort_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ServerIdlePolicy ms =>
    rw [ok_eq_ok] at h'; subst h'
    exact ⟨hnil (h.same rfl rfl rfl rfl), fun x hx => by cases hx⟩
  | Entropy id port case =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨entropy_inv s ⟨id, port, case⟩ h s1 hs1, fun x hx => by cases hx⟩
  | Drain =>
    ok_simp h'
    obtain ⟨o, q, hpop, h'⟩ := h'
    obtain ⟨hq, ho⟩ := qgood_pop h.queue _ hpop
    have hs' : Inv cfg d { s with output := q } := h.output rfl hq rfl rfl
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil hs', fun x hx => by cases hx⟩
    · rename_i queued
      ok_simp h'
      obtain ⟨o1, ho1, rfl⟩ := h'
      refine ⟨hnil hs', fun x hx => ?_⟩
      simp only [Option.some.injEq] at hx
      subst hx
      exact outOk_of_queued queued (ho queued rfl) o1 ho1
  | Tick elapsed =>
    ok_simp h'
    obtain ⟨i, -, h'⟩ := h'
    split at h'
    · ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
      exact ⟨hnil (tick_inv s elapsed h s1 hs1), fun x hx => by cases hx⟩
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | ReduceUdp handle size =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (reduce_udp_inv s handle size h s1 hs1), fun x hx => by cases hx⟩
  | Cancel handle =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (cancel_inv s handle h s1 hs1), fun x hx => by cases hx⟩

end DnsResolverInv
