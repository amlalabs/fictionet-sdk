import SshProofs.Lemmas.Codec
import PzBe
import FictionetProtoSshPz

/-! # Effect lemmas for the readers of `crates/protocols/ssh/src/ssh.rs`

`fixed`, `uint32`, `byte`, `string`, `part`, `field`, `Boolean.parse`,
`Content.limit`, `fits`, and `DisconnectReason.of`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshReaders

open Ssh Ssh.WireProps SshPacket SshCodec

/-- The octets a span covers. -/
def spb (l : List U8) (sp : fictionet_codec.parse.Span) : Bytes :=
  octs (l.slice sp.start.val sp.end.val)

theorem drop_cons4 (l : List U8) (a : Nat) (h : a + 4 ≤ l.length) :
    (octs l).drop a = [oct l[a], oct l[a + 1], oct l[a + 2], oct l[a + 3]] ++ (octs l).drop (a + 4) := by
  rw [drop_index l a (by omega), drop_index l (a + 1) (by omega), drop_index l (a + 1 + 1) (by omega),
    drop_index l (a + 1 + 1 + 1) (by omega)]
  simp only [List.cons_append, List.nil_append, Nat.add_assoc]

/-- The four octets of `v`, most significant first, as `encU32` writes them. -/
theorem encU32_bytes (x0 x1 x2 x3 : U8) :
    encU32 (UInt32.ofNat (((x0.val * 256 + x1.val) * 256 + x2.val) * 256 + x3.val)) =
      [oct x0, oct x1, oct x2, oct x3] := by
  have b0 := x0.hBounds
  have b1 := x1.hBounds
  have b2 := x2.hBounds
  have b3 := x3.hBounds
  unfold encU32
  have hv : (UInt32.ofNat (((x0.val * 256 + x1.val) * 256 + x2.val) * 256 + x3.val)).toNat =
      ((x0.val * 256 + x1.val) * 256 + x2.val) * 256 + x3.val := by
    rw [UInt32.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits] at b0 b1 b2 b3
    omega
  rw [hv, SshPacket.beNat4]
  simp only [List.cons.injEq, and_true]
  simp only [UScalarTy.numBits] at b0 b1 b2 b3
  refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_⟩ <;>
    simp only [UInt8.toNat_ofNat', oct_toNat] <;> omega

/-- The try operator on a `Result` already computed. -/
macro "trysimp" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
  bind_tc_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, uncurry_apply_pair])

theorem branch_ok' {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err' {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

/-- The try operator on `Ok`, rewriting the head of the program only. -/
macro "tryok" : tactic => `(tactic| (rw [branch_ok', bind_ok]; split <;>
  (try (rename_i heq; cases heq)) <;> (try rw [uncurry_apply_pair])))

/-- The try operator on `Err`, rewriting the head of the program only. -/
macro "tryerr" : tactic => `(tactic| (rw [branch_err', bind_ok]; split <;>
  (try (rename_i heq; cases heq)) <;>
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]))

/-- What `uint32` reads at `a`: the four octets there, or nothing when fewer
are left. -/
def U32Read (source : Slice U8) (a : Usize) : core.result.Result (U32 × Usize) ssh.Error → Prop
  | .Ok (v, n) => n.val = a.val + 4 ∧ n.val ≤ source.length ∧
      (octs source.val).drop a.val = encU32 (UInt32.ofNat v.val) ++ (octs source.val).drop n.val
  | .Err e => e = ssh.CUT ∧ source.length < a.val + 4

theorem take4 (l : List U8) (a : Nat) (h : a + 4 ≤ l.length) :
    (l.drop a).take 4 = [l[a], l[a + 1], l[a + 2], l[a + 3]] := by
  have h0 : a < l.length := by omega
  have h1 : a + 1 < l.length := by omega
  have h2 : a + 1 + 1 < l.length := by omega
  have h3 : a + 1 + 1 + 1 < l.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2,
    List.drop_eq_getElem_cons h3]
  simp only [List.take_succ_cons, List.take_zero, Nat.add_assoc]

/-- What `fixed` reads at `a` for a struct of `N` octets: its octets, or
nothing when fewer are left. -/
def FixedRead {T : Type} (bytesOf : T → List U8) (N : Nat) (source : Slice U8) (a : Usize) :
    core.result.Result (T × Usize) ssh.Error → Prop
  | .Ok (v, n) => n.val = a.val + N ∧ a.val + N ≤ source.length ∧
      bytesOf v = (source.val.drop a.val).take N
  | .Err e => e = ssh.CUT ∧ source.length < a.val + N

/-- What `fixed` reads for a `fictionet-pz` struct of `N` octets. -/
theorem fixed_spec {T : Type} (I : fictionet_pz.FromBytes T) (N : Usize) (f : Std.Array U8 N → T)
    (bytesOf : T → List U8) (hR : ∀ s, I.read_from_prefix s = ok (Pz.readOf N f s))
    (hS : I.SIZE = ok N) (hrw : ∀ arr, bytesOf (f arr) = arr.val) (source : Slice U8) (a : Usize) :
    ssh.fixed I source a ⦃ r => FixedRead bytesOf N.val source a r ⦄ := by
  unfold ssh.fixed
  have hl : source.val.length = source.length := rfl
  by_cases h1 : a > Slice.len source
  · simp only [h1, ↓reduceIte, WP.spec_ok, FixedRead, true_and]
    scalar_tac
  · simp only [h1, ↓reduceIte]
    step
    rw [hR, bind_ok]
    simp only [Pz.readOf]
    by_cases h4 : tail.length < N.val
    · simp only [h4, ↓reduceDIte, WP.spec_ok, FixedRead, true_and]
      scalar_tac
    · simp only [h4, ↓reduceDIte, hS, bind_ok]
      step*
      simp only [FixedRead]
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      simp [Pz.headOf, hrw, __post3]

theorem fixed_u32_spec (source : Slice U8) (a : Usize) :
    ssh.fixed ssh.Uint32.Insts.Fictionet_pzFromBytes source a ⦃ r =>
      FixedRead ssh.Uint32.bytes 4 source a r ⦄ :=
  fixed_spec ssh.Uint32.Insts.Fictionet_pzFromBytes 4#usize ssh.Uint32.ofBytes ssh.Uint32.bytes
    (fun s => ssh.Uint32.read_from_prefix_eq s)
    (by simp only [ssh.Uint32.Insts.Fictionet_pzFromBytes, ssh.Uint32.Insts.Fictionet_pzFromBytes.SIZE])
    ssh.Uint32.read_write source a

theorem fixed_cookie_spec (source : Slice U8) (a : Usize) :
    ssh.fixed ssh.Cookie.Insts.Fictionet_pzFromBytes source a ⦃ r =>
      FixedRead ssh.Cookie.bytes 16 source a r ⦄ :=
  fixed_spec ssh.Cookie.Insts.Fictionet_pzFromBytes 16#usize ssh.Cookie.ofBytes ssh.Cookie.bytes
    (fun s => ssh.Cookie.read_from_prefix_eq s)
    (by simp only [ssh.Cookie.Insts.Fictionet_pzFromBytes, ssh.Cookie.Insts.Fictionet_pzFromBytes.SIZE])
    ssh.Cookie.read_write source a

theorem fixed_unimplemented_spec (source : Slice U8) (a : Usize) :
    ssh.fixed ssh.Unimplemented.Insts.Fictionet_pzFromBytes source a ⦃ r =>
      FixedRead ssh.Unimplemented.bytes 4 source a r ⦄ :=
  fixed_spec ssh.Unimplemented.Insts.Fictionet_pzFromBytes 4#usize ssh.Unimplemented.ofBytes
    ssh.Unimplemented.bytes (fun s => ssh.Unimplemented.read_from_prefix_eq s)
    (by simp only [ssh.Unimplemented.Insts.Fictionet_pzFromBytes,
      ssh.Unimplemented.Insts.Fictionet_pzFromBytes.SIZE])
    ssh.Unimplemented.read_write source a

theorem uint32_spec (source : Slice U8) (a : Usize) :
    ssh.uint32 source a ⦃ r => U32Read source a r ⦄ := by
  unfold ssh.uint32
  apply WP.spec_bind (fixed_u32_spec source a)
  intro r h
  rcases r with ⟨v, n⟩ | e <;> simp only [FixedRead] at h
  · obtain ⟨hn, h4, hv⟩ := h
    trysimp
    simp only [Pz.u32_get]
    step*
    simp only [U32Read]
    refine ⟨hn, by omega, ?_⟩
    have hl : source.val.length = source.length := rfl
    have hx : v.value = Std.Array.make 4#usize [source.val[a.val], source.val[a.val + 1],
        source.val[a.val + 2], source.val[a.val + 3]] (by simp) := by
      apply Std.Array.ext
      change ssh.Uint32.bytes v = _
      rw [hv, take4 source.val a.val h4]
      rfl
    rw [hx, Pz.be32_val, encU32_bytes, drop_cons4 source.val a.val h4, hn]
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp [U32Read]
    omega

/-! ## One octet -/

def ByteRead (source : Slice U8) (a : Usize) : core.result.Result (U8 × Usize) ssh.Error → Prop
  | .Ok (b, n) => n.val = a.val + 1 ∧ n.val ≤ source.length ∧
      (octs source.val).drop a.val = oct b :: (octs source.val).drop n.val
  | .Err e => e = ssh.CUT ∧ source.length ≤ a.val

theorem byte_spec (source : Slice U8) (a : Usize) : ssh.byte source a ⦃ r => ByteRead source a r ⦄ := by
  unfold ssh.byte
  have hl : source.val.length = source.length := rfl
  by_cases h : a ≥ Slice.len source
  · simp only [h, ↓reduceIte, WP.spec_ok, ByteRead, true_and]
    scalar_tac
  · simp only [h, ↓reduceIte]
    have h' : a.val < source.length := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨n, hn⟩
    simp only [ByteRead]
    refine ⟨hn, by omega, ?_⟩
    rw [drop_index source.val a.val (by omega), ← hb, hn]

/-! ## Strings (RFC 4251 section 5) -/

theorem beNat4_inj (m n : Nat) (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) (h : beNat 4 m = beNat 4 n) :
    m = n := by
  have h1 := beVal_beNat 4 m
  have h2 := beVal_beNat 4 n
  rw [h] at h1
  rw [h1] at h2
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  rw [this, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h2
  omega

theorem encU32_ofNat (v : Nat) (h : v < 2 ^ 32) : encU32 (UInt32.ofNat v) = beNat 4 v := by
  unfold encU32
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem split_at_len (L : List U8) (p k : Nat) :
    octs (L.drop p) = octs ((L.drop p).take k) ++ (octs L).drop (p + k) := by
  rw [← octs_drop L (p + k), ← octs_append, ← List.drop_drop, List.take_append_drop]

/-- Named fields of a successful `ssh.string` read. -/
structure StrReadOk (source : Slice U8) (a : Usize) (limit : Nat)
    (sp : fictionet_codec.parse.Span) (n : Usize) : Prop where
  start_eq : sp.start.val = a.val + 4
  end_eq : sp.end = n
  in_bounds : n.val ≤ source.length
  ge_start : a.val + 4 ≤ n.val
  len_le : n.val - (a.val + 4) ≤ limit
  drop_eq : (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val

/-- What `string` reads at `a`: a uint32 length and that many octets, no
more than `limit`; or nothing when no such string is there. -/
def StrRead (source : Slice U8) (a : Usize) (limit : Nat) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => StrReadOk source a limit sp n
  | .Err _ => ¬ ∃ x rest, (octs source.val).drop a.val = encStr x ++ rest ∧ x.length ≤ limit

theorem string_spec (source : Slice U8) (a limit : Usize) (hlim : limit.val < 2 ^ 32) :
    ssh.string source a limit ⦃ r => StrRead source a limit.val r ⦄ := by
  unfold ssh.string
  have hl : source.val.length = source.length := rfl
  apply WP.spec_bind (uint32_spec source a)
  intro r h
  rcases r with ⟨v, n⟩ | e <;> simp only [U32Read] at h
  · obtain ⟨hn, h4, hd⟩ := h
    trysimp
    step*
    · rename_i hbig
      simp only [StrRead]
      rintro ⟨x, rest, hx, hxl⟩
      have hv := v.hBounds
      rw [encU32_ofNat v.val (by simpa using hv)] at hd
      have hx' : (octs source.val).drop a.val = beNat 4 x.length ++ (x ++ rest) := by
        rw [hx, encStr, List.append_assoc]
      have h4b : beNat 4 x.length = beNat 4 v.val := by
        have := congrArg (List.take 4) (hx'.symm.trans hd)
        simpa [beNat_length] using this
      have := beNat4_inj _ _ (by omega) (by simpa using hv) h4b
      scalar_tac
    · rename_i hsmall hcut
      simp only [StrRead]
      rintro ⟨x, rest, hx, hxl⟩
      have hv := v.hBounds
      rw [encU32_ofNat v.val (by simpa using hv)] at hd
      have hx' : (octs source.val).drop a.val = beNat 4 x.length ++ (x ++ rest) := by
        rw [hx, encStr, List.append_assoc]
      have h4b : beNat 4 x.length = beNat 4 v.val := by
        have := congrArg (List.take 4) (hx'.symm.trans hd)
        simpa [beNat_length] using this
      have hxv := beNat4_inj _ _ (by omega) (by simpa using hv) h4b
      have hlen := congrArg List.length hx'
      simp only [List.length_drop, octs_length, List.length_append, beNat_length] at hlen
      scalar_tac
    · rename_i hsmall hfit
      simp only [StrRead]
      have hv := v.hBounds
      have hc : length1.val = v.val := by rw [length1_post]; scalar_tac
      exact {
        start_eq := by scalar_tac
        end_eq := by simp
        in_bounds := by scalar_tac
        ge_start := by scalar_tac
        len_le := by scalar_tac
        drop_eq := by
          rw [encU32_ofNat v.val (by simpa using hv)] at hd
          rw [hd, encStr, List.append_assoc]
          unfold spb List.slice
          simp only
          congr 1
          · congr 1
            simp only [octs_length, List.length_take, List.length_drop]
            scalar_tac
          · rw [hn, ← octs_drop, split_at_len source.val (a.val + 4) («end».val - (a.val + 4)),
              show a.val + 4 + («end».val - (a.val + 4)) = «end».val by scalar_tac]
      }
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp [StrRead]
    intro x rest hx
    have := congrArg List.length hx
    simp only [List.length_drop, octs_length, List.length_append, encStr_length] at this
    omega

/-! ## Fields of a kind -/

/-- The longest content `field` reads of a kind. -/
def climit : ssh.Content → Nat
  | .Name => 64
  | _ => 32768

theorem max_payload_eq : ssh.MAX_PAYLOAD = 32768#usize := by
  simp [ssh.MAX_PAYLOAD]

theorem unimplemented_bytes_eq (u : ssh.Unimplemented) :
    ssh.Unimplemented.bytes u = u.sequence.val := by
  unfold ssh.Unimplemented.bytes
  rfl

theorem content_limit_eq (k : ssh.Content) :
    ∃ l : Usize, ssh.Content.limit k = ok l ∧ l.val = climit k := by
  cases k <;>
    exact ⟨_, rfl, by
      simp [climit, SshCodec.max_name_val, max_payload_eq]⟩

theorem part_spec (source : Slice U8) (sp : fictionet_codec.parse.Span) :
    ssh.part source sp ⦃ r => match r with
      | .Ok d => sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ source.length ∧
          d.val = source.val.slice sp.start.val sp.end.val
      | .Err e => e = .Shape .Span ∧ ¬ (sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ source.length) ⦄ := by
  unfold ssh.part
  have hl : source.val.length = source.length := rfl
  by_cases h : (decide (sp.start > sp.end) || decide (sp.end > Slice.len source)) = true
  · simp only [h, ↓reduceIte, WP.spec_ok, true_and]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    scalar_tac
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    step*
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    simp only [List.slice, *]
    simp [List.take_take, List.drop_take]

theorem encStr_prefix (x y r r' : Bytes) (hx : x.length < 2 ^ 32) (hy : y.length < 2 ^ 32)
    (h : encStr x ++ r = encStr y ++ r') : x = y ∧ r = r' := by
  unfold encStr at h
  simp only [List.append_assoc] at h
  have h4 : beNat 4 x.length = beNat 4 y.length := by
    have := congrArg (List.take 4) h
    simpa [beNat_length] using this
  have hxy := beNat4_inj _ _ hx hy h4
  rw [h4] at h
  have h' := List.append_cancel_left h
  have : x = (x ++ r).take x.length := by simp
  have hx' : x = y := by
    rw [this, h', hxy]; simp
  subst hx'
  exact ⟨rfl, List.append_cancel_left h'⟩

/-- Named fields of a successful `ssh.field` read. -/
structure FieldReadOk (source : Slice U8) (a : Usize) (k : ssh.Content)
    (sp : fictionet_codec.parse.Span) (n : Usize) : Prop where
  start_eq : sp.start.val = a.val + 4
  end_eq : sp.end = n
  in_bounds : n.val ≤ source.length
  ge_start : a.val + 4 ≤ n.val
  len_le : (spb source.val sp).length ≤ climit k
  rule_ok : contentRule k (spb source.val sp) = true
  drop_eq : (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val

/-- What `field` reads at `a` for a kind: a string of that kind, as
`contentRule` gives it; or nothing when no such string is there. -/
def FieldRead (source : Slice U8) (a : Usize) (k : ssh.Content) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => FieldReadOk source a k sp n
  | .Err _ => ¬ ∃ x rest, (octs source.val).drop a.val = encStr x ++ rest ∧ x.length ≤ climit k ∧
      contentRule k x = true

theorem field_spec (source : Slice U8) (a : Usize) (k : ssh.Content) :
    ssh.field source a k ⦃ r => FieldRead source a k r ⦄ := by
  unfold ssh.field
  obtain ⟨l, hl, hlv⟩ := content_limit_eq k
  rw [hl, bind_ok]
  have hlim : l.val < 2 ^ 32 := by rw [hlv]; cases k <;> simp [climit]
  apply WP.spec_bind (string_spec source a l hlim)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [StrRead] at h
  · have hst := h.start_eq
    have hen := h.end_eq
    have hn := h.in_bounds
    have hge := h.ge_start
    have hlen := h.len_le
    have hd := h.drop_eq
    trysimp
    apply WP.spec_bind (part_spec source sp)
    intro r2 h2
    rcases r2 with d | e2 <;> simp only at h2
    · obtain ⟨-, -, hdv⟩ := h2
      trysimp
      apply WP.spec_bind (content_check_spec k d)
      intro r3 h3
      have hspb : octs d.val = spb source.val sp := by rw [hdv]; rfl
      rw [hspb] at h3
      have hlen' : (spb source.val sp).length = n.val - (a.val + 4) := by
        simp [spb, List.slice, hst, hen]; scalar_tac
      by_cases hc : contentRule k (spb source.val sp) = true
      · rw [ite_pos' hc] at h3
        subst h3
        trysimp
        simp only [WP.spec_ok, FieldRead]
        exact {
          start_eq := hst
          end_eq := hen
          in_bounds := hn
          ge_start := hge
          len_le := by omega
          rule_ok := hc
          drop_eq := hd
        }
      · rw [ite_neg' hc] at h3
        subst h3
        trysimp
        simp [FieldRead]
        intro x rest hx hxl
        rw [Bool.eq_false_iff]
        intro hxc
        have hx' : x.length < 2 ^ 32 := by cases k <;> simp [climit] at hxl <;> omega
        have hs' : (spb source.val sp).length < 2 ^ 32 := by
          have h1 : (spb source.val sp).length ≤ climit k := by rw [hlen', ← hlv]; exact hlen
          cases k <;> simp only [climit] at h1 <;> omega
        obtain ⟨rfl, -⟩ := encStr_prefix _ _ _ _ hx' hs' (hx.symm.trans hd)
        exact hc hxc
    · exfalso
      obtain ⟨-, hbad⟩ := h2
      apply hbad
      refine ⟨by scalar_tac, by rw [hen]; exact hn⟩
  · trysimp
    simp [FieldRead]
    intro x rest hx hxl
    rw [Bool.eq_false_iff]
    intro hxc
    exact h ⟨x, rest, hx, by omega⟩

/-! ## Booleans, lengths, reason codes -/

def BoolRead (source : Slice U8) (a : Usize) : core.result.Result (ssh.Boolean × Usize) ssh.Error → Prop
  | .Ok (b, n) => n.val = a.val + 1 ∧ n.val ≤ source.length ∧
      (octs source.val).drop a.val = oct b.value :: (octs source.val).drop n.val
  | .Err e => e = ssh.CUT ∧ source.length ≤ a.val

theorem boolean_parse_spec (source : Slice U8) (a : Usize) :
    ssh.Boolean.parse source a ⦃ r => BoolRead source a r ⦄ := by
  unfold ssh.Boolean.parse
  apply WP.spec_bind (byte_spec source a)
  intro r h
  rcases r with ⟨b, n⟩ | e <;> simp only [ByteRead] at h
  · step*
    simp only [BoolRead]
    exact h
  · simp only [WP.spec_ok, BoolRead]
    exact h

theorem span_len_eq (sp : fictionet_codec.parse.Span) :
    ∃ l : Usize, fictionet_codec.parse.Span.len sp = ok l ∧ l.val = sp.end.val - sp.start.val := by
  refine ⟨_, rfl, ?_⟩
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := sp.end.hBounds
  simp only [UScalar.val] at this
  omega

theorem sat_add_eq (x y : Usize) (h : x.val + y.val ≤ 4294967295) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  rw [core.num.Usize.saturating_add_val_eq]
  have : 4294967295 ≤ UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  omega

theorem usize_max_ge : 4294967295 ≤ UScalar.max UScalarTy.Usize := by
  simp only [UScalar.max, UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem fits_eq (size : Usize) :
    ssh.fits size = ok (if size.val ≤ 32768 then .Ok () else .Err .Length) := by
  unfold ssh.fits
  have : ssh.MAX_PAYLOAD.val = 32768 := by simp [ssh.MAX_PAYLOAD]
  by_cases h : size.val ≤ 32768
  · rw [ite_pos' h, ite_pos' (by scalar_tac)]
  · rw [ite_neg' h, ite_neg' (by scalar_tac)]

theorem disconnect_code_ok (dr : ssh.DisconnectReason) :
    ∃ c, ssh.DisconnectReason.code dr = ok c := by
  cases dr <;> exact ⟨_, rfl⟩

theorem reason_of_code (c : U32) :
    ∃ dr, ssh.DisconnectReason.of c = ok dr ∧ ssh.DisconnectReason.code dr = ok c := by
  unfold ssh.DisconnectReason.of
  split <;> (refine ⟨_, rfl, ?_⟩; simp_all [ssh.DisconnectReason.code]) <;> rfl

end SshReaders
