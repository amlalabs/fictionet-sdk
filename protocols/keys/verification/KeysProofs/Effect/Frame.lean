import KeysProofs.Effect.Constants

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KeysProofs.Effect

/-! ## `Frame` creation and contents ingestion -/

/-- A fresh frame, as `Frame::new` makes it. -/
def fresh (kind : keys.Kind) (slot : Usize) : keys.Frame :=
  keys.Frame.mk (.Ok ()) kind (Std.Array.repeat 10#usize fictionet_codec.parse.Span.EMPTY)
    0#usize slot 0#u8 0#u8 0#u8 false 0#usize (some 0#u128) 0#u8 0#usize 0#usize

theorem frame_new_effect (kind : keys.Kind) (slot : Usize) :
    keys.Frame.new kind slot = ok (fresh kind slot) := rfl

/-- Outcome of `Frame::advance_byte`. -/
structure AdvanceByteOutcome (f : keys.Frame) (b : U8) where
  n : Usize
  o : Option U128
  lenEq : n.val = f.length.val + 1
  oidEq : o.map (·.val) = (if f.kind = .Oid then accNat (f.oid.map (·.val)) b.val else f.oid.map (·.val))
  call : keys.Frame.advance_byte f b = ok (.Ok (),
    { f with first := if f.length = 0#usize then b else f.first,
             second := if f.length = 1#usize then b else f.second,
             nonzero := if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero,
             length := n, oid := o })

theorem advance_byte_effect (f : keys.Frame) (b : U8) (h : f.length.val < Usize.max) :
    Nonempty (AdvanceByteOutcome f b) := by
  have hadd := Usize.checked_add_bv_spec f.length 1#usize
  obtain ⟨n, hn, hv⟩ : ∃ n : Usize, Usize.checked_add f.length 1#usize = some n ∧
      n.val = f.length.val + 1 := by
    split at hadd
    · rename_i z hz; exact ⟨z, hz, by simpa using hadd.2.1⟩
    · simp at hadd; omega
  obtain ⟨o', ho', hov⟩ := oid_step_effect f.oid b
  by_cases hk : f.kind = .Oid
  · refine ⟨{
      n := n, o := o', lenEq := hv, oidEq := by simp [hk, hov]
      call := by
        simp only [keys.Frame.advance_byte, kind_eq_effect, hk, ho', lift, hn,
          core.option.Option.ok_or, Library.result_branch_ok, bind_ok, decide_true, decide_false,
          reduceCtorEq, ↓reduceIte]
        split_ifs <;> simp_all
    }⟩
  · refine ⟨{
      n := n, o := f.oid, lenEq := hv, oidEq := by simp [hk]
      call := by
        simp only [keys.Frame.advance_byte, kind_eq_effect, hk, lift, hn,
          core.option.Option.ok_or, Library.result_branch_ok, bind_ok, decide_false, ↓reduceIte]
        split_ifs <;> simp_all
    }⟩

/-! ## `Frame::is_oid`, `algorithm_code`, and `curve_width` -/

theorem is_oid_loop_effect (f : keys.Frame) (e : Slice U8) :
    ∀ (k : Nat) (acc : Option U128) (i : Usize), e.val.length - i.val = k →
      i.val ≤ e.val.length →
      ∃ b, keys.Frame.is_oid_loop f e acc i = ok b ∧
        (b = true ↔ f.length.val = e.val.length ∧ ∃ v, f.oid.map (·.val) = some v ∧
          (e.val.drop i.val).foldl (fun o b => accNat o b.val) (acc.map (·.val)) = some v) := by
  intro k
  induction k with
  | zero =>
    intro acc i hk hle
    have hi : i.val = e.val.length := by omega
    rw [keys.Frame.is_oid_loop]
    have hnlt : ¬ (i < Slice.len e) := by
      intro h; have : i.val < (Slice.len e).val := h; simp at this; omega
    simp only [hnlt, ↓reduceIte, hi, List.drop_length, List.foldl_nil]
    by_cases hl : f.length.val = e.val.length
    · have hlen : ¬ (f.length != Slice.len e) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq; simp [hl]
      simp only [hlen, Bool.false_eq_true, ↓reduceIte]
      cases ho : f.oid with
      | none => exact ⟨false, by simp, by simp⟩
      | some r =>
        cases acc with
        | none => exact ⟨false, by simp, by simp⟩
        | some w =>
          refine ⟨decide (r = w), by simp, ?_⟩
          simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq, hl, true_and]
          constructor
          · rintro rfl; exact ⟨_, rfl, rfl⟩
          · rintro ⟨v, rfl, h⟩; exact UScalar.eq_of_val_eq h.symm
    · have hlen : (f.length != Slice.len e) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; apply hl; have := congrArg UScalar.val he; simpa using this
      simp only [hlen, ↓reduceIte]
      exact ⟨false, rfl, by simp [hl]⟩
  | succ k ih =>
    intro acc i hk hle
    have hi : i.val < e.val.length := by omega
    rw [keys.Frame.is_oid_loop]
    have hlt : i < Slice.len e := by
      have : i.val < (Slice.len e).val := by simp; omega
      exact this
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) e i =
        ok (some e.val[i.val]) := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, hi]; rfl
    obtain ⟨o', ho', hov⟩ := oid_step_effect acc e.val[i.val]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by have := e.property; scalar_tac))
    have hi1v' : i1.val = i.val + 1 := by scalar_tac
    simp only [hlt, ↓reduceIte, hget, ho', hi1, bind_ok]
    obtain ⟨b, hb, hbv⟩ := ih o' i1 (by omega) (by omega)
    refine ⟨b, hb, ?_⟩
    rw [hbv]
    have hdrop : e.val.drop i.val = e.val[i.val] :: e.val.drop i1.val := by
      rw [hi1v']; exact List.drop_eq_getElem_cons hi
    rw [hdrop, List.foldl_cons, hov]

theorem is_oid_effect (f : keys.Frame) (e : Slice U8) :
    ∃ b, keys.Frame.is_oid f e = ok b ∧
      (b = true ↔ f.length.val = e.val.length ∧ ∃ v, f.oid.map (·.val) = some v ∧
        accList e.val = some v) := by
  obtain ⟨b, hb, hbv⟩ := is_oid_loop_effect f e _ (some 0#u128) 0#usize rfl (by simp)
  exact ⟨b, by simp [keys.Frame.is_oid, hb], by simpa [accList] using hbv⟩

theorem algorithm_code_effect (f : keys.Frame)
    (bRsa bEc bEcDh bEcMqv bEd25519 bX25519 bX448 bEd448 : Bool)
    (hRsa : keys.Frame.is_oid f fictionet_proto_x509.x509.oid.RSA_ENCRYPTION = ok bRsa)
    (hEc : keys.Frame.is_oid f fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY = ok bEc)
    (hEcDh : keys.Frame.is_oid f keys.ids.EC_DH = ok bEcDh)
    (hEcMqv : keys.Frame.is_oid f keys.ids.EC_MQV = ok bEcMqv)
    (hEd25519 : keys.Frame.is_oid f fictionet_proto_x509.x509.oid.ED25519 = ok bEd25519)
    (hX25519 : keys.Frame.is_oid f keys.ids.X25519 = ok bX25519)
    (hX448 : keys.Frame.is_oid f keys.ids.X448 = ok bX448)
    (hEd448 : keys.Frame.is_oid f keys.ids.ED448 = ok bEd448) :
    keys.Frame.algorithm_code f = ok (
      if bRsa then .Ok 1#u8 else if bEc then .Ok 2#u8 else if bEcDh then .Ok 2#u8
      else if bEcMqv then .Ok 2#u8 else if bEd25519 then .Ok 3#u8
      else if bX25519 then .Ok 4#u8 else if bX448 then .Ok 5#u8
      else if bEd448 then .Ok 6#u8 else .Err .Algorithm) := by
  simp only [keys.Frame.algorithm_code, hRsa, hEc, hEcDh, hEcMqv, hEd25519, hX25519, hX448, hEd448,
    alg_RSA_effect, alg_EC_effect, alg_ED25519_effect, alg_X25519_effect, alg_X448_effect,
    alg_ED448_effect, bind_ok]
  cases bRsa <;> cases bEc <;> cases bEcDh <;> cases bEcMqv <;> cases bEd25519 <;>
    cases bX25519 <;> cases bX448 <;> cases bEd448 <;> rfl

theorem curve_width_effect (f : keys.Frame) (bP256 bP384 bP521 : Bool)
    (hP256 : keys.Frame.is_oid f fictionet_proto_x509.x509.oid.PRIME256V1 = ok bP256)
    (hP384 : keys.Frame.is_oid f fictionet_proto_x509.x509.oid.SECP384R1 = ok bP384)
    (hP521 : keys.Frame.is_oid f keys.ids.SECP521R1 = ok bP521) :
    keys.Frame.curve_width f = ok (
      if bP256 then .Ok 32#usize else if bP384 then .Ok 48#usize
      else if bP521 then .Ok 66#usize else .Err .Algorithm) := by
  simp only [keys.Frame.curve_width, hP256, hP384, hP521, bind_ok]
  cases bP256 <;> cases bP384 <;> cases bP521 <;> rfl

/-! ## `Frame::finish_tag` and `Frame::advance_tag` -/

theorem finish_tag_closure_effect (a b : fictionet_proto_asn1.asn1.Tag) :
    keys.Frame.finish_tag.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once b a =
      ok (decide (a ≠ b)) := by
  simp [keys.Frame.finish_tag.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, tag_eq_effect]

theorem finish_tag_effect (f : keys.Frame) (tag : fictionet_proto_asn1.asn1.Tag) (kind : keys.Kind)
    (slot slot1 : Usize) (hs : slot1.val = slot.val + 1) :
    keys.Frame.finish_tag f tag kind slot =
      ok (if kindTag kind = some tag ∨ kindTag kind = none then (.Ok (kind, slot), { f with next := slot1 })
        else (.Err .Shape, f)) := by
  cases hk : kindTag kind with
  | none =>
    simp [keys.Frame.finish_tag, kind_tag_effect, hk, core.option.Option.is_some_and, lift,
      cadd1 slot slot1 hs, core.option.Option.ok_or, Library.result_branch_ok]
  | some t =>
    by_cases ht : t = tag
    · subst ht
      simp [keys.Frame.finish_tag, kind_tag_effect, hk, core.option.Option.is_some_and,
        finish_tag_closure_effect, lift, cadd1 slot slot1 hs, core.option.Option.ok_or,
        Library.result_branch_ok]
    · simp [keys.Frame.finish_tag, kind_tag_effect, hk, core.option.Option.is_some_and,
        finish_tag_closure_effect, ht, Ne.symm ht]

theorem adv_pki0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .PrivateKeyInfo) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki1_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .PrivateKeyInfo) (hn : f.next = 1#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .AlgorithmIdentifier 1#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki2_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .PrivateKeyInfo) (hn : f.next = 2#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Octets 2#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pki3_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .PrivateKeyInfo) (hn : f.next = 3#usize) (ht : t ≠ ctx 0#u32 true) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .ImplicitBits 4#usize := by
  simp [keys.Frame.advance_tag, hk, hn, tag_context_effect, tag_constructed_effect, tag_eq_effect, ht]

theorem adv_alg0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .AlgorithmIdentifier) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Oid 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_alg1_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .AlgorithmIdentifier) (hn : f.next = 1#usize) :
    keys.Frame.advance_tag f t =
      keys.Frame.finish_tag f t (if f.algorithm = 1#u8 then .Null else .Oid) 1#usize := by
  by_cases ha : f.algorithm = 1#u8 <;> simp [keys.Frame.advance_tag, hk, hn, alg_RSA_effect, ha]

theorem adv_ec0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .EcPrivateKey) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_ec1_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .EcPrivateKey) (hn : f.next = 1#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Octets 1#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_ec2_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .EcPrivateKey) (hn : f.next = 2#usize) :
    keys.Frame.advance_tag f t = (if t = ctx 0#u32 true then keys.Frame.finish_tag f t .Parameters 2#usize
      else keys.Frame.finish_tag f t .PublicKey 3#usize) := by
  by_cases ht : t = ctx 0#u32 true <;>
    simp [keys.Frame.advance_tag, hk, hn, tag_context_effect, tag_constructed_effect, tag_eq_effect, ht]

theorem adv_ec3_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .EcPrivateKey) (hn : f.next = 3#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .PublicKey 3#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_params0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .Parameters) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Oid 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_pk0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .PublicKey) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Bits 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_rsa0_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .RsaPrivateKey) (hn : f.next = 0#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Version 0#usize := by
  simp [keys.Frame.advance_tag, hk, hn]

theorem adv_rsa_int_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .RsaPrivateKey) (h1 : 1 ≤ f.next.val) (h8 : f.next.val ≤ 8) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Integer f.next := by
  have hle1 : (1#usize : Usize) ≤ f.next := by show (1#usize).val ≤ f.next.val; simpa using h1
  have hle8 : f.next ≤ (8#usize : Usize) := by show f.next.val ≤ (8#usize).val; simpa using h8
  have hc : f.next.val = 1 ∨ f.next.val = 2 ∨ f.next.val = 3 ∨ f.next.val = 4 ∨ f.next.val = 5 ∨
      f.next.val = 6 ∨ f.next.val = 7 ∨ f.next.val = 8 := by omega
  unfold keys.Frame.advance_tag
  rcases hc with h | h | h | h | h | h | h | h <;> simp [h, hk, hle1, hle8]

theorem adv_rsa9_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .RsaPrivateKey) (hn : f.next = 9#usize) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .OtherPrimeInfos 9#usize := by
  have : ¬ f.next ≤ (8#usize : Usize) := by rw [hn]; decide
  simp [keys.Frame.advance_tag, hk, hn, this]

theorem adv_opi_int_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .OtherPrimeInfo) (h2 : f.next.val ≤ 2) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .Integer f.next := by
  have hle0 : (0#usize : Usize) ≤ f.next := by show (0#usize).val ≤ f.next.val; simp
  have hle2 : f.next ≤ (2#usize : Usize) := by show f.next.val ≤ (2#usize).val; simpa using h2
  have hc : f.next.val = 0 ∨ f.next.val = 1 ∨ f.next.val = 2 := by omega
  unfold keys.Frame.advance_tag
  rcases hc with h | h | h <;> simp [h, hk, hle0, hle2]

theorem adv_opis_effect (f : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (hk : f.kind = .OtherPrimeInfos) :
    keys.Frame.advance_tag f t = keys.Frame.finish_tag f t .OtherPrimeInfo 0#usize := by
  unfold keys.Frame.advance_tag
  split <;> simp [hk]

/-! ## `Frame::finish` across all `Kind`s -/

theorem finish_curve_effect (f : keys.Frame)
    (hk : f.kind = .Ed25519PrivateKey ∨ f.kind = .X25519PrivateKey ∨
          f.kind = .X448PrivateKey ∨ f.kind = .Ed448PrivateKey) :
    let want := match f.kind with
      | .Ed25519PrivateKey => 32 | .X25519PrivateKey => 32
      | .X448PrivateKey => 56 | .Ed448PrivateKey => 57 | _ => 0
    keys.Frame.finish f = ok (if f.length.val = want then .Ok () else .Err .Length) := by
  rcases hk with h | h | h | h
  · simp only [keys.Frame.finish, h, kind_curve_key_length_effect, bind_ok, usize_bne]
    by_cases hl : f.length.val = 32 <;> simp [hl]
  · simp only [keys.Frame.finish, h, kind_curve_key_length_effect, bind_ok, usize_bne]
    by_cases hl : f.length.val = 32 <;> simp [hl]
  · simp only [keys.Frame.finish, h, kind_curve_key_length_effect, bind_ok, usize_bne]
    by_cases hl : f.length.val = 56 <;> simp [hl]
  · simp only [keys.Frame.finish, h, kind_curve_key_length_effect, bind_ok, usize_bne]
    by_cases hl : f.length.val = 57 <;> simp [hl]

theorem finish_bits_effect (f : keys.Frame) (hk : f.kind = .Bits ∨ f.kind = .ImplicitBits) :
    keys.Frame.finish f = ok (if f.length.val < 2 ∨ f.first.val ≠ 0 then .Err .Bits else .Ok ()) := by
  rcases hk with hk | hk
  all_goals
    by_cases h2 : f.length.val < 2
    · have : f.length < 2#usize := by show f.length.val < (2#usize).val; simpa using h2
      simp [keys.Frame.finish, hk, this, h2]
    · have : ¬ f.length < 2#usize := by intro h; have : f.length.val < 2 := h; omega
      have h0 : (f.first = 0#u8) ↔ f.first.val = 0 :=
        ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
      by_cases hf : f.first.val = 0
      · simp [keys.Frame.finish, hk, this, h2, h0.mpr hf, hf]
      · have : f.first ≠ 0#u8 := fun h => hf (h0.mp h)
        simp [keys.Frame.finish, hk, this, h2, hf]

theorem finish_version_effect (f : keys.Frame) (hk : f.kind = .Version) :
    keys.Frame.finish f =
      ok (if f.length.val = 1 ∧ f.first.val ≤ 1 then .Ok () else .Err .Version) := by
  by_cases h1 : f.length.val = 1
  · have : f.length = 1#usize := UScalar.eq_of_val_eq (by simpa using h1)
    by_cases h2 : f.first.val ≤ 1
    · have : ¬ (f.first > 1#u8) := by intro h; have : f.first.val > 1 := h; omega
      simp [keys.Frame.finish, hk, usize_bne, h1, h2, this]
    · have : f.first > 1#u8 := by show f.first.val > 1; omega
      simp [keys.Frame.finish, hk, usize_bne, h1, h2, this]
  · simp [keys.Frame.finish, hk, usize_bne, h1]

/-- Frame kinds whose `Frame::finish` unconditionally returns `Ok ()`. -/
inductive SimpleFinishKind : keys.Kind → Prop where
  | octets : SimpleFinishKind .Octets
  | oid : SimpleFinishKind .Oid
  | null : SimpleFinishKind .Null

theorem finish_simple_effect (f : keys.Frame) (hk : SimpleFinishKind f.kind) :
    keys.Frame.finish f = ok (.Ok ()) := by
  cases hfk : f.kind <;> rw [hfk] at hk <;> cases hk <;> simp [keys.Frame.finish, hfk]

theorem finish_algid_effect (f : keys.Frame) (hk : f.kind = .AlgorithmIdentifier) :
    keys.Frame.finish f = ok (if f.algorithm.val ≠ 0 ∧ f.next.val =
        (if f.algorithm.val = 1 ∨ f.algorithm.val = 2 then 2 else 1) then .Ok () else .Err .Algorithm) := by
  have h0 : (f.algorithm = 0#u8) ↔ f.algorithm.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases ha : f.algorithm.val = 0
  · simp [keys.Frame.finish, hk, h0.mpr ha, ha]
  · have : f.algorithm ≠ 0#u8 := fun h => ha (h0.mp h)
    by_cases hb : f.algorithm.val = 1 ∨ f.algorithm.val = 2
    · simp [keys.Frame.finish, hk, this, ha, algorithm_components_effect, hb, usize_bne]; split <;> rfl
    · simp [keys.Frame.finish, hk, this, ha, algorithm_components_effect, hb, usize_bne]; split <;> rfl

theorem finish_pki_effect (f : keys.Frame) (hk : f.kind = .PrivateKeyInfo) :
    keys.Frame.finish f = ok (if f.next.val < 3 then .Err .Shape
      else if f.version.val = 0 ∧ f.next.val = 5 then .Err .Version else .Ok ()) := by
  by_cases h3 : f.next.val < 3
  · have : f.next < 3#usize := by show f.next.val < (3#usize).val; simpa using h3
    simp [keys.Frame.finish, hk, this, h3]
  · have : ¬ f.next < 3#usize := by intro h; have : f.next.val < 3 := h; omega
    have hv : (f.version = 0#u8) ↔ f.version.val = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    have hn : (f.next = 5#usize) ↔ f.next.val = 5 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    simp [keys.Frame.finish, hk, this, h3, hv, hn]; split <;> rfl

theorem finish_one_effect (f : keys.Frame) (hk : f.kind = .Parameters ∨ f.kind = .PublicKey) :
    keys.Frame.finish f = ok (if f.next.val = 1 then .Ok () else .Err .Shape) := by
  by_cases h : f.next.val = 1 <;> rcases hk with hk | hk <;> simp [keys.Frame.finish, hk, usize_bne, h]

theorem finish_ec_effect (f : keys.Frame) (hk : f.kind = .EcPrivateKey) :
    keys.Frame.finish f = ok (if f.curve_len.val = 0 then .Err .Shape
      else if f.key_len.val ≠ f.curve_len.val then .Err .Length else .Ok ()) := by
  have h0 : (f.curve_len = 0#usize) ↔ f.curve_len.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases hc : f.curve_len.val = 0
  · simp [keys.Frame.finish, hk, h0.mpr hc, hc]
  · have : f.curve_len ≠ 0#usize := fun h => hc (h0.mp h)
    by_cases hk2 : f.key_len.val = f.curve_len.val
    · have : f.key_len = f.curve_len := UScalar.eq_of_val_eq hk2
      simp [keys.Frame.finish, hk, hc, h0, this]
    · have : f.key_len ≠ f.curve_len := fun h => hk2 (by rw [h])
      simp [keys.Frame.finish, hk, hc, h0, this, hk2]

theorem finish_integer_effect (f : keys.Frame) (hk : f.kind = .Integer) :
    keys.Frame.finish f = ok (if 128 ≤ f.first.val ∨ f.nonzero = false then .Err .Integer else .Ok ()) := by
  simp only [keys.Frame.finish, hk, lift, bind_ok, first_bit]
  by_cases h1 : 128 ≤ f.first.val <;> cases hn : f.nonzero <;> simp [h1, hn]

theorem finish_rsa_effect (f : keys.Frame) (hk : f.kind = .RsaPrivateKey) :
    keys.Frame.finish f = ok (if f.next.val < 9 then .Err .Shape
      else if (f.version.val = 1) ≠ (f.next.val = 10) then .Err .Version else .Ok ()) := by
  have hv : (f.version = 1#u8) ↔ f.version.val = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  have hn : (f.next = 10#usize) ↔ f.next.val = 10 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases h9 : f.next.val < 9
  · have : f.next < 9#usize := by show f.next.val < (9#usize).val; simpa using h9
    simp [keys.Frame.finish, hk, this, h9]
  · have : ¬ f.next < 9#usize := by intro h; have : f.next.val < 9 := h; omega
    simp only [keys.Frame.finish, hk, this, h9, ↓reduceIte, hv, hn]
    by_cases a : f.version.val = 1 <;> by_cases b : f.next.val = 10 <;> simp [a, b]

theorem finish_opi_effect (f : keys.Frame) (hk : f.kind = .OtherPrimeInfo) :
    keys.Frame.finish f = ok (if f.next.val = 3 then .Ok () else .Err .Shape) := by
  by_cases h : f.next.val = 3 <;> simp [keys.Frame.finish, hk, usize_bne, h]

theorem finish_opis_effect (f : keys.Frame) (hk : f.kind = .OtherPrimeInfos) :
    keys.Frame.finish f = ok (if f.next.val = 0 then .Err .Shape else .Ok ()) := by
  have hn : (f.next = 0#usize) ↔ f.next.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  by_cases h : f.next.val = 0 <;> simp [keys.Frame.finish, hk, hn, h]

end KeysProofs.Effect
