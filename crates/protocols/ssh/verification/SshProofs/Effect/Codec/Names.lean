import FictionetProtoSsh
import SshProofs.Lemmas.Packet
import SshProofs.Lemmas.TextFacts

/-! # The field checks over the translation

`crates/protocols/ssh/src/ssh.rs`: `check_names`, `check_tags`, `check_utf8` and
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

theorem max_name_val : ssh.MAX_NAME.val = 64 := by
  simp [ssh.MAX_NAME]

theorem name_octet_spec (st : ssh.NameState) (c : U8) (hinv : st.label_len.val ≤ st.name_len.val) :
    ssh.name_octet st c ⦃ r => match r with
      | .Ok st' => nstep (nst st) (oct c) = some (nst st') ∧ st'.label_len.val ≤ st'.name_len.val
      | .Err e => e = .Name ∧ nstep (nst st) (oct c) = none ⦄ := by
  unfold ssh.name_octet
  have hc : c.val < 256 := c.hBounds
  have hmax : ssh.MAX_NAME.val = 64 := max_name_val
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


end SshCodec
