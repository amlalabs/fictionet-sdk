import FictionetProtoSsh
import SshProofs.Lemmas.Packet
import SshProofs.Lemmas.TextFacts

/-! # The field checks over the translation

`protocols/ssh/src/ssh.rs`: `check_names`, `check_tags`, `check_utf8` and
`check_mpint` against the content rules of the RFC spec (`validAlgName`,
`validLangTag`, `validUtf8`, `mpintMinimal`), through the models of
`SshNameFacts` and `SshTextFacts`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshCodec

open Ssh Ssh.WireProps SshPacket SshNameFacts SshTextFacts

/-! ## Octets -/

theorem oct_lt (c : U8) (n : Nat) (hn : n < 256) : oct c < UInt8.ofNat n ↔ c.val < n := by
  rw [UInt8.lt_iff_toNat_lt, oct_toNat, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by simpa using hn)]

theorem nat_lor_alpha : ∀ n < 256,
    (decide (97 ≤ n ||| 32) && decide (n ||| 32 ≤ 122) || decide (48 ≤ n) && decide (n ≤ 57)) =
      ((decide (65 ≤ n) && decide (n ≤ 90) || decide (97 ≤ n) && decide (n ≤ 122)) ||
        decide (48 ≤ n) && decide (n ≤ 57)) := by
  decide +kernel

theorem alphanumeric_eq (c : U8) : ssh.alphanumeric c = ok (alnum (oct c)) := by
  unfold ssh.alphanumeric
  simp only [lift, bind_ok, ok.injEq]
  have hc : c.val < 256 := c.hBounds
  have h := nat_lor_alpha c.val hc
  unfold alnum isAlpha isDigit
  simp only [UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv, UScalar.val_or]
  convert h using 2 <;> simp

/-- UInt8 and U8 comparisons and equalities as natural numbers. -/
macro "natcmp" : tactic =>
  `(tactic| simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, oct_toNat,
    UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, UScalar.lt_equiv, UScalar.le_equiv,
    UScalar.eq_equiv, ne_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or,
    not_and, Nat.not_lt, Nat.not_le, gt_iff_lt, ge_iff_le] at *)

theorem oct_eq_iff (a b : U8) : oct a = oct b ↔ a = b := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat h
    simpa using this
  · intro h; rw [h]

theorem oct_beq (x y : U8) : (oct x == oct y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : oct x ≠ oct y := fun e => h ((oct_eq_iff x y).mp e)
    simp [h, this]

/-! ## Names -/

/-- The model's reading of a name check's state. -/
def nst (st : ssh.NameState) : NSt :=
  ⟨st.name_len.val, (match st.part with | .Local => false | .Domain => true), st.label_len.val,
    oct st.last⟩

theorem name_whole_eq (st : ssh.NameState) : ssh.name_whole st = ok (nwhole (nst st)) := by
  unfold ssh.name_whole
  rw [alphanumeric_eq]
  have e46 : (oct st.last == (46 : UInt8)) = decide (st.last = 46#u8) := oct_beq st.last 46#u8
  have e0 : decide (st.label_len = 0#usize) = decide (st.label_len.val = 0) := by
    simp [UScalar.eq_equiv]
  cases hp : st.part <;>
    simp [nwhole, nst, dwhole, hp, Nat.pos_iff_ne_zero, e46, e0, Bool.and_comm]

theorem name_octet_spec (st : ssh.NameState) (c : U8) (hinv : st.label_len.val ≤ st.name_len.val) :
    ssh.name_octet st c ⦃ r => match r with
      | .Ok st' => nstep (nst st) (oct c) = some (nst st') ∧ st'.label_len.val ≤ st'.name_len.val
      | .Err e => e = .Name ∧ nstep (nst st) (oct c) = none ⦄ := by
  unfold ssh.name_octet
  have hc : c.val < 256 := c.hBounds
  have hmax : ssh.MAX_NAME.val = 64 := by simp [ssh.MAX_NAME]
  split
  · rename_i hg
    have hg' : oct c < 33 ∨ 126 < oct c ∨ 64 ≤ (nst st).len := by
      simp only [nst]; natcmp; scalar_tac
    simp only [WP.spec_ok, true_and]
    unfold nstep
    rw [ite_pos' hg']
  · rename_i hg
    have hg' : ¬ (oct c < 33 ∨ 126 < oct c ∨ 64 ≤ (nst st).len) := by
      simp only [nst]; natcmp; scalar_tac
    have hlen : st.name_len.val < 64 := by natcmp; scalar_tac
    have hns : nstep (nst st) (oct c) = if (nst st).dom = false then
        some ⟨(nst st).len + 1, oct c == 64, 0, oct c⟩ else
        (dstep ⟨(nst st).label, (nst st).last⟩ (oct c)).map
          (fun d => ⟨(nst st).len + 1, true, d.label, d.last⟩) := by
      unfold nstep; rw [ite_neg' hg']
    rw [hns]
    step as ⟨i, hi⟩
    cases hp : st.part
    · simp only [hp]
      have hd : (nst st).dom = false := by simp [nst, hp]
      rw [ite_pos' hd]
      have e64 : (oct c == (64 : UInt8)) = decide (c = 64#u8) := oct_beq c 64#u8
      split
      · rename_i h64
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        simp [nst, e64, h64, hi]
        rfl
      · rename_i h64
        simp only [WP.spec_ok]
        refine ⟨?_, by simp⟩
        simp [nst, hp, e64, h64, hi]
    · simp only [hp]
      have hd : ¬ (nst st).dom = false := by simp [nst, hp]
      rw [ite_neg' hd]
      have hlab : (nst st).label = st.label_len.val := rfl
      have hlast : (nst st).last = oct st.last := rfl
      rw [hlab, hlast]
      split
      · rename_i h46
        rw [alphanumeric_eq]
        simp only [bind_ok]
        have h46' : oct c = 46 := by rw [h46]; rfl
        have hds : dstep ⟨st.label_len.val, oct st.last⟩ (oct c) =
            if st.label_len.val = 0 ∨ alnum (oct st.last) = false then none
            else some ⟨0, oct c⟩ := by
          unfold dstep; rw [ite_pos' h46']
        rw [hds]
        split
        · rename_i hbad
          simp only [WP.spec_ok, true_and]
          have hbad' : st.label_len.val = 0 ∨ alnum (oct st.last) = false := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
            rcases hbad with h | h
            · left; simpa [UScalar.eq_equiv] using h
            · right; simpa using h
          rw [ite_pos' hbad']
          rfl
        · rename_i hgood
          simp only [WP.spec_ok]
          have hgood' : ¬ (st.label_len.val = 0 ∨ alnum (oct st.last) = false) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hgood
            rintro (h | h)
            · exact hgood.1 (UScalar.eq_of_val_eq (by simpa using h))
            · exact hgood.2 (by simp [h])
          rw [ite_neg' hgood']
          refine ⟨?_, by simp⟩
          simp [nst, hp, hi, h46']
      · rename_i h46
        rw [alphanumeric_eq]
        simp only [bind_ok]
        have h46' : oct c ≠ 46 := by
          intro e; apply h46; exact (oct_eq_iff c 46#u8).mp e
        have hds : dstep ⟨st.label_len.val, oct st.last⟩ (oct c) =
            if alnum (oct c) = true ∨ (oct c = 45 ∧ 0 < st.label_len.val) then
              some ⟨st.label_len.val + 1, oct c⟩ else none := by
          unfold dstep; rw [ite_neg' h46']
        rw [hds]
        split
        · rename_i hok
          step as ⟨j, hj⟩
          have hok' : alnum (oct c) = true ∨ (oct c = 45 ∧ 0 < st.label_len.val) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
            rcases hok with h | ⟨h1, h2⟩
            · exact Or.inl h
            · right; refine ⟨by rw [h1]; rfl, by scalar_tac⟩
          rw [ite_pos' hok']
          refine ⟨?_, by scalar_tac⟩
          simp [nst, hp, hi, hj]
        · rename_i hbad
          simp only [WP.spec_ok, true_and]
          have hbad' : ¬ (alnum (oct c) = true ∨ (oct c = 45 ∧ 0 < st.label_len.val)) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hbad
            rintro (h | ⟨h1, h2⟩)
            · exact hbad.1 h
            · exact hbad.2 ((oct_eq_iff c 45#u8).mp h1) (by scalar_tac)
          rw [ite_neg' hbad']
          rfl

theorem drop_index (l : List U8) (i : Nat) (h : i < l.length) :
    (octs l).drop i = oct l[i] :: (octs l).drop (i + 1) := by
  unfold octs
  rw [← List.map_drop, ← List.map_drop, List.drop_eq_getElem_cons h]
  rfl

theorem drop_length (l : List U8) : (octs l).drop l.length = [] := by
  simp [octs]

theorem nst_start : nst ssh.NAME_START = nstart := by
  simp [nst, nstart, ssh.NAME_START]
  rfl

/-- The loop of `check_names` decides `namesLoop` on the octets from `at`. -/
theorem check_names_loop_spec (data : Slice U8) (list : Bool) (st : ssh.NameState) (a : Usize)
    (ha : a.val ≤ data.length) (hinv : st.label_len.val ≤ st.name_len.val) :
    ssh.check_names_loop data list st a ⦃ r =>
      r = if namesLoop list (octs data.val).isEmpty (nst st) ((octs data.val).drop a.val)
        then .Ok () else .Err .Name ⦄ := by
  have hdl : data.val.length = data.length := rfl
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a st with
  | _ k ih =>
  rw [ssh.check_names_loop]
  split
  · rename_i hlt
    have hlt' : a.val < data.length := by scalar_tac
    step as ⟨octet, hoct⟩
    rw [drop_index data.val a.val (by omega), ← hoct]
    split
    · rename_i h44
      have h44' : oct octet = 44 := by rw [h44]; rfl
      simp only [namesLoop, h44', ↓reduceIte]
      rw [name_whole_eq]
      simp only [bind_ok]
      split
      · rename_i hbad
        simp only [WP.spec_ok]
        have : (list && nwhole (nst st)) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
          rcases hbad with h | h <;> simp [h]
        simp [this]
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
          Bool.not_eq_false, not_not] at hgood
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) ssh.NAME_START a1
          (by omega) (by simp [ssh.NAME_START]) rfl)
        intro r hr
        rw [hr, nst_start, show a1.val = a.val + 1 by omega]
        simp [hgood.1, hgood.2]
    · rename_i h44
      have h44' : oct octet ≠ 44 := by
        intro e; apply h44; exact (oct_eq_iff octet 44#u8).mp e
      simp only [namesLoop, h44', ↓reduceIte]
      have hspec := name_octet_spec st octet hinv
      apply WP.spec_bind hspec
      rintro (st' | e) hr
      · obtain ⟨hstep, hinv'⟩ := hr
        simp only [hstep, Option.map_some, Option.getD_some]
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) st' a1 (by omega) hinv' rfl)
        intro r hr
        rw [hr, show a1.val = a.val + 1 by omega]
      · obtain ⟨rfl, hstep⟩ := hr
        simp [hstep]
  · rename_i hge
    have ha' : a.val = data.length := by scalar_tac
    rw [ha', ← hdl, drop_length]
    simp only [namesLoop]
    step as ⟨b, hb⟩
    rw [name_whole_eq]
    simp only [bind_ok]
    have he : (octs data.val).isEmpty = b := by
      have : (octs data.val).isEmpty = decide (data.length = 0) := by
        unfold octs Slice.length; cases data.val <;> simp
      rw [this]
      cases b <;> simp_all
    rw [he]
    split
    · rename_i hbad
      simp only [WP.spec_ok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
      have : ((list && b) || nwhole (nst st)) = false := by
        simp only [Bool.or_eq_false_iff]
        refine ⟨?_, by simpa using hbad.2⟩
        cases hl : list
        · rfl
        · simp only [hl, Bool.true_and] at hbad ⊢
          cases b <;> simp_all
      simp [this]
    · rename_i hgood
      simp only [WP.spec_ok]
      have : ((list && b) || nwhole (nst st)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at hgood
        cases h1 : (list && b) <;> cases h2 : nwhole (nst st) <;> simp_all
      simp [this]

/-- What `check_names` accepts: one name `validAlgName`, or a list, empty or
of names `validAlgName`. -/
def namesRule : ssh.Items → Bytes → Bool
  | .One, d => validAlgName d
  | .List, d => d.isEmpty || (splitOnByte 44 d).all validAlgName

theorem check_names_spec (data : Slice U8) (items : ssh.Items) :
    ssh.check_names data items ⦃ r =>
      r = if namesRule items (octs data.val) then .Ok () else .Err .Name ⦄ := by
  unfold ssh.check_names
  cases items
  · simp only [bind_ok]
    apply WP.spec_mono (check_names_loop_spec data false ssh.NAME_START 0#usize (by simp)
      (by simp [ssh.NAME_START]))
    intro r hr
    rw [hr, nst_start]
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp only [h0, List.drop_zero, namesRule, namesLoop_one]
    rfl
  · simp only [bind_ok]
    apply WP.spec_mono (check_names_loop_spec data true ssh.NAME_START 0#usize (by simp)
      (by simp [ssh.NAME_START]))
    intro r hr
    rw [hr, nst_start]
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp only [h0, List.drop_zero, namesRule, namesLoop_list]
    rfl

/-! ## Language tags -/

theorem nat_lor_letter : ∀ n < 256,
    (decide (97 ≤ n ||| 32) && decide (n ||| 32 ≤ 122)) =
      (decide (65 ≤ n) && decide (n ≤ 90) || decide (97 ≤ n) && decide (n ≤ 122)) := by
  decide +kernel

theorem letter_eq (c : U8) :
    (decide (97#u8 ≤ c ||| 32#u8) && decide (c ||| 32#u8 ≤ 122#u8)) = isAlpha (oct c) := by
  have hc : c.val < 256 := c.hBounds
  have h := nat_lor_letter c.val hc
  unfold isAlpha
  simp only [UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv, UScalar.val_or]
  convert h using 2 <;> simp

theorem digit_eq (c : U8) : (decide (48#u8 ≤ c) && decide (c ≤ 57#u8)) = isDigit (oct c) := by
  unfold isDigit
  simp only [UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv]
  simp

/-- The loop of `check_tags` decides `tagsLoop` on the octets from `at`. -/
theorem check_tags_loop_spec (data : Slice U8) (list : Bool) (n : Usize) (sub : Bool) (a : Usize)
    (ha : a.val ≤ data.length) (hn : n.val ≤ 8) :
    ssh.check_tags_loop data list n sub a ⦃ r =>
      r = if tagsLoop list (octs data.val).isEmpty n.val sub ((octs data.val).drop a.val)
        then .Ok () else .Err .Name ⦄ := by
  have hdl : data.val.length = data.length := rfl
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a n sub with
  | _ k ih =>
  rw [ssh.check_tags_loop]
  split
  · rename_i hlt
    have hlt' : a.val < data.length := by scalar_tac
    step as ⟨octet, hoct⟩
    rw [drop_index data.val a.val (by omega), ← hoct]
    split
    · rename_i h44
      have h44' : oct octet = 44 := by rw [h44]; rfl
      simp only [tagsLoop, h44', ↓reduceIte]
      split
      · rename_i hbad
        simp only [WP.spec_ok]
        have : (list && decide (n.val ≠ 0)) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
          rcases hbad with h | h
          · simp [h]
          · simp [UScalar.eq_equiv] at h; simp [h]
        simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_not,
          Bool.not_eq_false] at hgood
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) 0#usize false a1
          (by omega) (by simp) rfl)
        intro r hr
        rw [hr, show a1.val = a.val + 1 by omega]
        have hn0 : n.val ≠ 0 := by
          intro e; apply hgood.2; exact UScalar.eq_of_val_eq (by simpa using e)
        simp [hgood.1, hn0]
    · rename_i h44
      have h44' : oct octet ≠ 44 := by
        intro e; apply h44; exact (oct_eq_iff octet 44#u8).mp e
      simp only [tagsLoop, h44', ↓reduceIte]
      split
      · rename_i h45
        have h45' : oct octet = 45 := by rw [h45]; rfl
        simp only [h45', ↓reduceIte]
        split
        · rename_i h0
          simp only [WP.spec_ok]
          have : n.val = 0 := by simpa [UScalar.eq_equiv] using h0
          simp [this]
        · rename_i h0
          step as ⟨a1, ha1⟩
          apply WP.spec_mono (ih (data.length - a1.val) (by omega) 0#usize true a1
            (by omega) (by simp) rfl)
          intro r hr
          rw [hr, show a1.val = a.val + 1 by omega]
          have hn0 : n.val ≠ 0 := by
            intro e; apply h0; exact UScalar.eq_of_val_eq (by simpa using e)
          simp [hn0]
      · rename_i h45
        have h45' : oct octet ≠ 45 := by
          intro e; apply h45; exact (oct_eq_iff octet 45#u8).mp e
        simp only [h45', ↓reduceIte]
        step as ⟨i1, hi1, hi1b⟩
        step as ⟨i2, hi2, hi2b⟩
        have hcls : ((decide (97#u8 ≤ i1) && decide (i2 ≤ 122#u8)) ||
            (sub && (decide (48#u8 ≤ octet) && decide (octet ≤ 57#u8)))) =
            (isAlpha (oct octet) || (sub && isDigit (oct octet))) := by
          have e1 : i1 = octet ||| 32#u8 := UScalar.eq_of_val_eq (by rw [hi1])
          have e2 : i2 = octet ||| 32#u8 := UScalar.eq_of_val_eq (by rw [hi2])
          rw [e1, e2, letter_eq, digit_eq]
        split
        · rename_i hok
          have hok' : (isAlpha (oct octet) || (sub && isDigit (oct octet))) = true := by
            rw [← hcls]; simpa using hok
          rw [ite_pos' hok']
          step as ⟨n1, hn1⟩
          split
          · rename_i hbig
            simp only [WP.spec_ok]
            have : ¬ n.val + 1 ≤ 8 := by scalar_tac
            simp [this]
          · rename_i hsmall
            step as ⟨a1, ha1⟩
            apply WP.spec_mono (ih (data.length - a1.val) (by omega) n1 sub a1
              (by omega) (by scalar_tac) rfl)
            intro r hr
            rw [hr, show a1.val = a.val + 1 by omega, hn1]
            have : n.val + 1 ≤ 8 := by scalar_tac
            simp [this]
        · rename_i hbad
          have hbad' : ¬ (isAlpha (oct octet) || (sub && isDigit (oct octet))) = true := by
            rw [← hcls]; simpa using hbad
          rw [ite_neg' hbad']
          simp
  · rename_i hge
    have ha' : a.val = data.length := by scalar_tac
    rw [ha', ← hdl, drop_length]
    simp only [tagsLoop]
    step as ⟨b, hb⟩
    have he : (octs data.val).isEmpty = b := by
      have : (octs data.val).isEmpty = decide (data.length = 0) := by
        unfold octs Slice.length; cases data.val <;> simp
      rw [this]
      cases b <;> simp_all
    rw [he]
    split
    · rename_i hbad
      simp only [WP.spec_ok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
      have hn0 : n.val = 0 := by simpa [UScalar.eq_equiv] using hbad.2
      have hb' : b = false := by simpa using hbad.1
      simp [hn0, hb']
    · rename_i hgood
      simp only [WP.spec_ok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at hgood
      have : (b || decide (n.val ≠ 0)) = true := by
        cases b
        · have := hgood (by simp)
          have : n.val ≠ 0 := fun e => this (UScalar.eq_of_val_eq (by simpa using e))
          simp [this]
        · rfl
      simp only [this, ↓reduceIte]

/-- What `check_tags` accepts: one tag `validLangTag` (or none), or a list,
empty or of tags `validLangTag` and not empty. -/
def tagsRule : ssh.Items → Bytes → Bool
  | .One, d => validLangTag d
  | .List, d => d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)

theorem check_tags_spec (data : Slice U8) (items : ssh.Items) :
    ssh.check_tags data items ⦃ r =>
      r = if tagsRule items (octs data.val) then .Ok () else .Err .Name ⦄ := by
  unfold ssh.check_tags
  have h0 : (0#usize : Usize).val = 0 := rfl
  cases items
  · simp only [bind_ok]
    apply WP.spec_mono (check_tags_loop_spec data false 0#usize false 0#usize (by simp) (by simp))
    intro r hr
    rw [hr]
    simp only [h0, List.drop_zero, tagsRule, tagsLoop_one]
    rfl
  · simp only [bind_ok]
    apply WP.spec_mono (check_tags_loop_spec data true 0#usize false 0#usize (by simp) (by simp))
    intro r hr
    rw [hr]
    simp only [h0, List.drop_zero, tagsRule, tagsLoop_list]
    rfl

/-! ## UTF-8 -/

theorem oct_lt_oct (a b : U8) : oct a < oct b ↔ a < b := by
  rw [UInt8.lt_iff_toNat_lt, oct_toNat, oct_toNat, UScalar.lt_equiv]

theorem oct_le_oct (a b : U8) : oct a ≤ oct b ↔ a ≤ b := by
  rw [UInt8.le_iff_toNat_le, oct_toNat, oct_toNat, UScalar.le_equiv]

/-- The model's reading of the UTF-8 check's state. -/
def ust (st : ssh.Utf8State) : USt := ⟨st.left.val, oct st.low, oct st.high⟩

theorem utf8_lead_spec (c : U8) :
    ssh.utf8_lead c ⦃ r => match r with
      | .Ok st => ulead (oct c) = some (ust st)
      | .Err e => e = .Utf8 ∧ ulead (oct c) = none ⦄ := by
  unfold ssh.utf8_lead ulead
  simp only [ssh.utf8_due, bind_ok]
  split
  · rename_i h
    rw [ite_pos' (show oct c < 0xc2 from (oct_lt_oct c 194#u8).mpr h)]
    simp
  rename_i h
  rw [ite_neg' (show ¬ oct c < 0xc2 from fun e => h ((oct_lt_oct c 194#u8).mp e))]
  split
  · rename_i h1
    rw [ite_pos' (show oct c ≤ 0xdf from (oct_le_oct c 223#u8).mpr h1)]
    simp only [WP.spec_ok]; rfl
  rename_i h1
  rw [ite_neg' (show ¬ oct c ≤ 0xdf from fun e => h1 ((oct_le_oct c 223#u8).mp e))]
  split
  · rename_i h2
    rw [ite_pos' (show oct c = 0xe0 from by rw [h2]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h2
  rw [ite_neg' (show ¬ oct c = 0xe0 from fun e => h2 ((oct_eq_iff c 224#u8).mp e))]
  split
  · rename_i h3
    rw [ite_pos' (show oct c = 0xed from by rw [h3]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h3
  rw [ite_neg' (show ¬ oct c = 0xed from fun e => h3 ((oct_eq_iff c 237#u8).mp e))]
  split
  · rename_i h4
    rw [ite_pos' (show oct c ≤ 0xef from (oct_le_oct c 239#u8).mpr h4)]
    simp only [WP.spec_ok]; rfl
  rename_i h4
  rw [ite_neg' (show ¬ oct c ≤ 0xef from fun e => h4 ((oct_le_oct c 239#u8).mp e))]
  split
  · rename_i h5
    rw [ite_pos' (show oct c = 0xf0 from by rw [h5]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h5
  rw [ite_neg' (show ¬ oct c = 0xf0 from fun e => h5 ((oct_eq_iff c 240#u8).mp e))]
  split
  · rename_i h6
    rw [ite_pos' (show oct c ≤ 0xf3 from (oct_le_oct c 243#u8).mpr h6)]
    simp only [WP.spec_ok]; rfl
  rename_i h6
  rw [ite_neg' (show ¬ oct c ≤ 0xf3 from fun e => h6 ((oct_le_oct c 243#u8).mp e))]
  split
  · rename_i h7
    rw [ite_pos' (show oct c = 0xf4 from by rw [h7]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h7
  rw [ite_neg' (show ¬ oct c = 0xf4 from fun e => h7 ((oct_eq_iff c 244#u8).mp e))]
  simp

theorem utf8_octet_spec (st : ssh.Utf8State) (c : U8) :
    ssh.utf8_octet st c ⦃ r => match r with
      | .Ok st' => ustep (ust st) (oct c) = some (ust st')
      | .Err e => e = .Utf8 ∧ ustep (ust st) (oct c) = none ⦄ := by
  unfold ssh.utf8_octet ustep
  split
  · rename_i hpos
    have hpos' : 0 < (ust st).left := by simp only [ust]; scalar_tac
    rw [ite_pos' hpos']
    split
    · rename_i hbad
      have hbad' : oct c < (ust st).low ∨ (ust st).high < oct c := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h | h
        · exact Or.inl ((oct_lt_oct c st.low).mpr h)
        · exact Or.inr ((oct_lt_oct st.high c).mpr h)
      rw [ite_pos' hbad']
      simp
    · rename_i hgood
      have hgood' : ¬ (oct c < (ust st).low ∨ (ust st).high < oct c) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgood
        rintro (h | h)
        · exact hgood.1 ((oct_lt_oct c st.low).mp h)
        · exact hgood.2 ((oct_lt_oct st.high c).mp h)
      rw [ite_neg' hgood']
      step as ⟨i, hi⟩
      simp only [Option.some.injEq, ust, USt.mk.injEq]
      refine ⟨by rw [hi], rfl, rfl⟩
  · rename_i hz
    have hz' : ¬ 0 < (ust st).left := by simp only [ust]; scalar_tac
    rw [ite_neg' hz']
    split
    · rename_i hlt
      rw [ite_pos' (show oct c < 0x80 from (oct_lt_oct c 128#u8).mpr hlt)]
      simp
    · rename_i hge
      rw [ite_neg' (show ¬ oct c < 0x80 from fun e => hge ((oct_lt_oct c 128#u8).mp e))]
      exact utf8_lead_spec c

theorem testBit7 : ∀ n < 256, Nat.testBit n 7 = false → n < 128 := by decide +kernel

theorem mask_bits : ∀ k < 8, (9259542123273814144#64 : BitVec 64)[8 * k + 7]! = true := by
  decide +kernel

/-- Eight octets whose little-endian word has no top bit set are ASCII. -/
theorem ascii_of_word (l : List U8) (w : BitVec 64)
    (hw : ∀ i : Nat, w[i]! = (BitVec.fromLEBytes (l.map U8.bv))[i]!)
    (h : (w &&& 9259542123273814144#64) = 0#64) (hl : l.length = 8) : ∀ c ∈ l, c.val < 128 := by
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hb := congrArg (fun v : BitVec 64 => v[8 * k + 7]!) h
  simp only [BitVec.getElem!_and, BitVec.getElem!_zero, hw, BitVec.fromLEBytes_getElem!,
    mask_bits k (by omega), Bool.and_true] at hb
  have e1 : (8 * k + 7) / 8 = k := by omega
  have e2 : (8 * k + 7) % 8 = 7 := by omega
  rw [e1, e2] at hb
  have hk' : k < (l.map U8.bv).length := by simp; omega
  have : (l.map U8.bv)[k]! = l[k].bv := by
    rw [getElem!_pos (l.map U8.bv) k hk']; simp
  rw [this] at hb
  apply testBit7 _ l[k].hBounds
  simpa [Byte.testBit] using hb

theorem take8 (l : List U8) (a : Nat) (h : a + 8 ≤ l.length) :
    (l.drop a).take 8 = [l[a], l[a + 1], l[a + 2], l[a + 3], l[a + 4], l[a + 5], l[a + 6],
      l[a + 7]] := by
  have h0 : a < l.length := by omega
  have h1 : a + 1 < l.length := by omega
  have h2 : a + 1 + 1 < l.length := by omega
  have h3 : a + 1 + 1 + 1 < l.length := by omega
  have h4 : a + 1 + 1 + 1 + 1 < l.length := by omega
  have h5 : a + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  have h6 : a + 1 + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  have h7 : a + 1 + 1 + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2,
    List.drop_eq_getElem_cons h3, List.drop_eq_getElem_cons h4, List.drop_eq_getElem_cons h5,
    List.drop_eq_getElem_cons h6, List.drop_eq_getElem_cons h7]
  simp only [List.take_succ_cons, List.take_zero, Nat.add_assoc]

theorem ascii8_spec (data : Slice U8) (a : Usize) (ha : a.val < data.length) :
    ssh.ascii8 data a ⦃ b => b = true →
      a.val + 8 ≤ data.length ∧ ∀ c ∈ ((octs data.val).drop a.val).take 8, c < 0x80 ⦄ := by
  unfold ssh.ascii8
  step as ⟨d, hd⟩
  split
  · simp
  · rename_i h8
    have h8' : a.val + 8 ≤ data.length := by scalar_tac
    have hdl : data.val.length = data.length := rfl
    step*
    intro hz
    refine ⟨h8', ?_⟩
    have hall := ascii_of_word [i2, i4, i6, i8, i10, i12, i14, i16] word.bv
      (fun i => by rw [word_post, BitVec.getElem!_cast]; rfl)
      (by
        have hz' : i17 = 0#u64 := by simpa using hz
        have := congrArg UScalar.bv hz'
        rw [i17_post1] at this
        simpa using this)
      rfl
    have hlist : ((octs data.val).drop a.val).take 8 =
        octs [i2, i4, i6, i8, i10, i12, i14, i16] := by
      rw [← octs_drop, ← octs_take, take8 data.val a.val (by omega)]
      simp only [i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post, i16_post,
        i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post]
    intro c hc
    rw [hlist] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have := hall x hx
    rw [UInt8.lt_iff_toNat_lt, oct_toNat]
    simpa using this

/-- The loop of `check_utf8` decides `uok` on the octets from `at`. -/
theorem check_utf8_loop_spec (data : Slice U8) (st : ssh.Utf8State) (a : Usize)
    (ha : a.val ≤ data.length) :
    ssh.check_utf8_loop data st a ⦃ r =>
      r = if uok (ust st) ((octs data.val).drop a.val) then .Ok () else .Err .Utf8 ⦄ := by
  have hdl : data.val.length = data.length := rfl
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a st with
  | _ k ih =>
  rw [ssh.check_utf8_loop]
  split
  · rename_i hlt
    have hlt' : a.val < data.length := by scalar_tac
    -- the fast path, or one octet
    have hfast : (if st.left = 0#u8 then ssh.ascii8 data a else ok false) ⦃ b => b = true →
        st.left.val = 0 ∧ a.val + 8 ≤ data.length ∧
          ∀ c ∈ ((octs data.val).drop a.val).take 8, c < 0x80 ⦄ := by
      split
      · rename_i h0
        apply WP.spec_mono (ascii8_spec data a hlt')
        intro b hb hbt
        obtain ⟨h1, h2⟩ := hb hbt
        exact ⟨by simpa [UScalar.eq_equiv] using h0, h1, h2⟩
      · simp
    apply WP.spec_bind hfast
    intro b hb
    split
    · rename_i hbt
      obtain ⟨h0, h8, hasc⟩ := hb hbt
      step as ⟨a1, ha1⟩
      apply WP.spec_mono (ih (data.length - a1.val) (by omega) st a1 (by omega) rfl)
      intro r hr
      rw [hr]
      have hsplit : (octs data.val).drop a.val =
          ((octs data.val).drop a.val).take 8 ++ (octs data.val).drop a1.val := by
        rw [show a1.val = a.val + 8 by omega, ← List.drop_drop, List.take_append_drop]
      have hrun : uok (ust st) ((octs data.val).drop a.val) = uok (ust st) ((octs data.val).drop a1.val) := by
        rw [hsplit]
        unfold uok
        rw [urun_append, urun_ascii (ust st) _ (by simp [ust, h0]) hasc, Option.bind_some]
      rw [hrun]
    · rename_i hbf
      step as ⟨octet, hoct⟩
      have hstep := utf8_octet_spec st octet
      apply WP.spec_bind hstep
      rintro (st' | e) hr
      · simp only
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) st' a1 (by omega) rfl)
        intro r hr'
        rw [hr', drop_index data.val a.val (by omega), ← hoct, uok_cons, hr,
          show a1.val = a.val + 1 by omega]
      · obtain ⟨rfl, hnone⟩ := hr
        simp only [WP.spec_ok]
        rw [drop_index data.val a.val (by omega), ← hoct, uok_cons, hnone]
        rfl
  · rename_i hge
    have ha' : a.val = data.length := by scalar_tac
    rw [ha', ← hdl, drop_length]
    split
    · rename_i hpos
      simp only [WP.spec_ok]
      have : uok (ust st) [] = false := by
        simp [uok, urun, ust]; scalar_tac
      rw [this]; rfl
    · rename_i hz
      simp only [WP.spec_ok]
      have : uok (ust st) [] = true := by
        simp [uok, urun, ust]; scalar_tac
      rw [this]; rfl

theorem check_utf8_spec (data : Slice U8) :
    ssh.check_utf8 data ⦃ r => r = if validUtf8 (octs data.val) then .Ok () else .Err .Utf8 ⦄ := by
  unfold ssh.check_utf8
  apply WP.spec_mono (check_utf8_loop_spec data ssh.UTF8_WHOLE 0#usize (by simp))
  intro r hr
  rw [hr]
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hw : ust ssh.UTF8_WHOLE = uwhole := by
    simp only [ust, uwhole, ssh.UTF8_WHOLE, USt.mk.injEq]
    exact ⟨rfl, rfl, rfl⟩
  rw [h0, List.drop_zero, hw, utf8Ok_eq]

/-! ## Multiple-precision integers -/

theorem check_mpint_spec (data : Slice U8) :
    ssh.check_mpint data ⦃ r => r = if mpintMinimal (octs data.val) then .Ok () else .Err .Mpint ⦄ := by
  unfold ssh.check_mpint
  have hdl : data.val.length = data.length := rfl
  dsimp only
  by_cases h2 : data.len ≥ 2#usize
  · rw [ite_pos' h2]
    have h2' : 2 ≤ data.length := by scalar_tac
    step as ⟨first, hf⟩
    step as ⟨second, hs⟩
    obtain ⟨x0, x1, rest, hx⟩ : ∃ x0 x1 rest, data.val = x0 :: x1 :: rest := by
      match h : data.val, h2' with
      | x0 :: x1 :: rest, _ => exact ⟨x0, x1, rest, rfl⟩
      | [], h' => simp [Slice.length, h] at h'
      | [_], h' => simp [Slice.length, h] at h'
    have e0 : first = x0 := by simp [hf, hx]
    have e1 : second = x1 := by simp [hs, hx]
    subst e0 e1
    rw [hx]
    simp only [octs, List.map_cons]
    have l128 : (128 : UInt8) ≤ oct second ↔ ¬ second < 128#u8 := by
      rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_le_oct]
      constructor <;> intro h <;> scalar_tac
    have g128 : oct second < 128 ↔ ¬ second ≥ 128#u8 := by
      rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_lt_oct]
      constructor <;> intro h <;> scalar_tac
    have key : mpintMinimal (oct first :: oct second :: List.map oct rest) = true ↔
        ¬ ((first = 0#u8 ∧ second < 128#u8) ∨ (first = 255#u8 ∧ second ≥ 128#u8)) := by
      rw [mpintMinimal_cons2]
      by_cases h0 : first = 0#u8
      · have e : oct first = 0 := by rw [h0]; rfl
        have n : ¬ (0#u8 : U8) = 255#u8 := by decide
        rw [ite_pos' e, decide_eq_true_iff, l128, h0]
        simp [n]
      · have e : ¬ oct first = 0 := fun x => h0 ((oct_eq_iff first 0#u8).mp x)
        rw [ite_neg' e]
        by_cases h1 : first = 255#u8
        · have e1 : oct first = 255 := by rw [h1]; rfl
          rw [ite_pos' e1, decide_eq_true_iff, g128, h1]
          simp
        · have e1 : ¬ oct first = 255 := fun x => h1 ((oct_eq_iff first 255#u8).mp x)
          rw [ite_neg' e1]
          simp [h0, h1]
    split
    · rename_i hbad
      simp only [WP.spec_ok]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbad
      have : ¬ mpintMinimal (oct first :: oct second :: List.map oct rest) = true :=
        fun h => (key.mp h) hbad
      rw [ite_neg' this]
    · rename_i hgood
      simp only [WP.spec_ok]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgood
      rw [ite_pos' (key.mpr hgood)]
  · rw [ite_neg' h2]
    by_cases h1 : data.len = 1#usize
    · rw [ite_pos' h1]
      step as ⟨x, hx⟩
      have hl : data.val.length = 1 := by scalar_tac
      obtain ⟨y, hy⟩ : ∃ y, data.val = [y] := by
        match h : data.val, hl with
        | [y], _ => exact ⟨y, rfl⟩
      have : x = y := by simp [hx, hy]
      subst this
      rw [hy]
      simp only [octs, List.map_cons, List.map_nil]
      split
      · rename_i hz
        subst hz
        simp only [WP.spec_ok]
        rfl
      · rename_i hz
        simp only [WP.spec_ok]
        have : oct x ≠ 0 := fun e => hz ((oct_eq_iff x 0#u8).mp e)
        simp [mpintMinimal, this]
    · rw [ite_neg' h1]
      simp only [WP.spec_ok]
      have hl : data.val.length = 0 := by scalar_tac
      rw [List.length_eq_zero_iff.mp hl]
      rfl

/-! ## Content rules -/

/-- What `Content::check` accepts: the RFC spec's rule for each kind of
string. -/
def contentRule : ssh.Content → Bytes → Bool
  | .Binary, _ => true
  | .Utf8, d => validUtf8 d
  | .Name, d => validAlgName d
  | .Names, d => d.isEmpty || (splitOnByte 44 d).all validAlgName
  | .Language, d => validLangTag d
  | .Languages, d => d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)
  | .Mpint, d => mpintMinimal d

/-- The error `Content::check` gives for content that breaks its rule. -/
def contentError : ssh.Content → ssh.Error
  | .Binary => .Name
  | .Utf8 => .Utf8
  | .Name | .Names | .Language | .Languages => .Name
  | .Mpint => .Mpint

theorem content_check_spec (k : ssh.Content) (data : Slice U8) :
    ssh.Content.check k data ⦃ r =>
      r = if contentRule k (octs data.val) then .Ok () else .Err (contentError k) ⦄ := by
  unfold ssh.Content.check
  cases k
  · simp [contentRule]
  · exact check_utf8_spec data
  · exact check_names_spec data .One
  · exact check_names_spec data .List
  · exact check_tags_spec data .One
  · exact check_tags_spec data .List
  · exact check_mpint_spec data

end SshCodec
