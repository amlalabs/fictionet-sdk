import DhcpEncodeComplete.Wire

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeCompleteInternal

/-! ### `translatedEncoder` and `Dhcp.EncoderCorrect` -/

/-- The canonical DHCP encoder built directly from `dhcp.encode_message` on a 65507-byte
output buffer. Mirrors `translatedEncoder` notation in `DhcpRfc.lean` verbatim so
`translatedEncoder_eq` holds by `rfl`. -/
def translatedEncoder (m : Dhcp.Message) : Option Dhcp.Bytes :=
  let ov : dhcp.Overload :=
    match m.file, m.sname with
    | .options, .options => .Both
    | .options, .text _ => .File
    | .text _, .options => .Sname
    | .text _, .text _ => .None
  let snameBytes : List U8 :=
    match m.sname with
    | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
    | .options => []
  let fileBytes : List U8 :=
    match m.file with
    | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
    | .options => []
  let pairs : List (UInt8 × Dhcp.Bytes) :=
    Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))
  let rawVals : List U8 :=
    (pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
  let entries : List dhcp.OptionEntry :=
    (pairs.foldl (fun (acc : List dhcp.OptionEntry × Nat) (p : UInt8 × Dhcp.Bytes) =>
      if h : acc.2 ≤ 65507 ∧ p.2.length ≤ 65507 then
        (acc.1 ++ [{ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                     start := UScalar.ofNatCore acc.2 (by have := h.1; scalar_tac)
                     len := UScalar.ofNatCore p.2.length (by have := h.2; scalar_tac) }],
         acc.2 + p.2.length)
      else (acc.1, acc.2 + p.2.length)) ([], 0)).1
  if h : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
      m.opts 0 = none ∧ m.opts 255 = none ∧
      snameBytes.length ≤ 63 ∧ fileBytes.length ≤ 127 ∧
      rawVals.length ≤ 65507 ∧ entries.length ≤ 254 then
    let hdr : dhcp.Header := {
      op := match m.op with | .bootRequest => 1#u8 | .bootReply => 2#u8
      htype := (⟨UInt8.toBitVec m.htype⟩ : U8)
      hlen := (⟨UInt8.toBitVec m.hlen⟩ : U8)
      hops := (⟨UInt8.toBitVec m.hops⟩ : U8)
      xid := (⟨UInt32.toBitVec m.xid⟩ : U32)
      secs := (⟨UInt16.toBitVec m.secs⟩ : U16)
      flags := UScalar.ofNatCore ((if m.broadcast then 32768 else 0) + m.reservedFlags.toNat)
        (by have := h.1; split <;> scalar_tac)
      ciaddr := (⟨UInt32.toBitVec m.ciaddr⟩ : U32)
      yiaddr := (⟨UInt32.toBitVec m.yiaddr⟩ : U32)
      siaddr := (⟨UInt32.toBitVec m.siaddr⟩ : U32)
      giaddr := (⟨UInt32.toBitVec m.giaddr⟩ : U32)
    }
    let fixed : dhcp.Fixed := {
      header := hdr
      chaddr := Array.make 16#usize (m.chaddr.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))) (by simp [h.2.1])
      overload := ov
    }
    let snameSl : Slice U8 := Slice.from snameBytes (Nat.le_trans h.2.2.2.2.1 (by scalar_tac))
    let fileSl : Slice U8 := Slice.from fileBytes (Nat.le_trans h.2.2.2.2.2.1 (by scalar_tac))
    let optSl : Slice dhcp.OptionEntry := Slice.from entries (Nat.le_trans h.2.2.2.2.2.2.2 (by scalar_tac))
    let valSl : Slice U8 := Slice.from rawVals (Nat.le_trans h.2.2.2.2.2.2.1 (by scalar_tac))
    let outSl : Slice U8 := Slice.from (List.replicate 65507 0#u8) (by rw [List.length_replicate]; scalar_tac)
    match Result.match (dhcp.encode_message fixed snameSl fileSl optSl valSl outSl) with
    | MatchResult.ok (core.result.Result.Ok len, out') =>
        some ((out'.val.take len.val).map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
    | _ => none
  else none

/-! ### Helpers for `pairs` / `entries` / `rawVals` round-trip -/

private theorem ofW_toW (x : UInt8) : ofW (⟨UInt8.toBitVec x⟩ : U8) = x := rfl

private theorem allCodes_length : Dhcp.allCodes.length = 254 := by
  unfold Dhcp.allCodes; simp

private theorem allCodes_nodup' : Dhcp.allCodes.Nodup := by
  unfold Dhcp.allCodes
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb h
  rw [List.mem_range] at ha hb
  have h1 := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : a + 1 < 256),
    Nat.mod_eq_of_lt (by omega : b + 1 < 256)] at h1
  omega

private theorem mem_allCodes_iff (c : UInt8) : c ∈ Dhcp.allCodes ↔ c ≠ 0 ∧ c ≠ 255 := by
  unfold Dhcp.allCodes
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    constructor
    · intro h; have h1 := congrArg UInt8.toNat h
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i + 1 < 256)] at h1
    · intro h; have h1 := congrArg UInt8.toNat h
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i + 1 < 256)] at h1; omega
  · rintro ⟨h0, h255⟩
    have hc0 : c.toNat ≠ 0 := fun h => h0 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h)))
    have hc255 : c.toNat ≠ 255 := fun h => h255 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h)))
    have hlt := c.toNat_lt
    refine ⟨c.toNat - 1, List.mem_range.mpr (by omega), ?_⟩
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat (c.toNat - 1 + 1)).toNat = c.toNat
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat - 1 + 1 < 256)]
    omega

private def buildEntries (pairs : List (UInt8 × Dhcp.Bytes)) (acc : List dhcp.OptionEntry × Nat) :
    List dhcp.OptionEntry × Nat :=
  pairs.foldl (fun (acc : List dhcp.OptionEntry × Nat) (p : UInt8 × Dhcp.Bytes) =>
    if h : acc.2 ≤ 65507 ∧ p.2.length ≤ 65507 then
      (acc.1 ++ [{ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                   start := UScalar.ofNatCore acc.2 (by have := h.1; scalar_tac)
                   len := UScalar.ofNatCore p.2.length (by have := h.2; scalar_tac) }],
       acc.2 + p.2.length)
    else (acc.1, acc.2 + p.2.length)) acc

private theorem buildEntries_spec (pairs : List (UInt8 × Dhcp.Bytes))
    (pre : List dhcp.OptionEntry) (off : Nat) (raw : List U8)
    (hlen : off + (pairs.flatMap (fun p => p.2)).length ≤ 65507)
    (hraw : (raw.drop off).take (pairs.flatMap (fun p => p.2)).length =
      (pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8)))
    (hraw_len : off + (pairs.flatMap (fun p => p.2)).length ≤ raw.length) :
    (buildEntries pairs (pre, off)).2 = off + (pairs.flatMap (fun p => p.2)).length ∧
    (buildEntries pairs (pre, off)).1.length = pre.length + pairs.length ∧
    (∀ j (hj : j < pre.length), (buildEntries pairs (pre, off)).1[j]? = some (pre[j]'hj)) ∧
    (∀ j (hj : j < pairs.length),
      ∃ e, (buildEntries pairs (pre, off)).1[pre.length + j]? = some e ∧
        e.code = (⟨UInt8.toBitVec (pairs[j]'hj).1⟩ : U8) ∧
        e.start.val + e.len.val ≤ raw.length ∧
        e.len.val = (pairs[j]'hj).2.length ∧
        (raw.slice e.start.val (e.start.val + e.len.val)).map ofW = (pairs[j]'hj).2) := by
  induction pairs generalizing pre off with
  | nil =>
    simp [buildEntries]
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append] at hlen hraw hraw_len ⊢
    have hcond : off ≤ 65507 ∧ p.2.length ≤ 65507 := ⟨by omega, by omega⟩
    have hstep : buildEntries (p :: rest) (pre, off) =
        buildEntries rest (pre ++ [{ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                                     start := UScalar.ofNatCore off (by have := hcond.1; scalar_tac)
                                     len := UScalar.ofNatCore p.2.length (by have := hcond.2; scalar_tac) }],
          off + p.2.length) := by
      simp [buildEntries, hcond]
    rw [hstep]
    have hraw_rest : (raw.drop (off + p.2.length)).take (rest.flatMap (fun p => p.2)).length =
        (rest.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) := by
      have h1 := congrArg (List.drop p.2.length) hraw
      rw [List.drop_take, List.drop_drop, List.map_append, List.drop_append] at h1
      have hdnil : (p.2.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))).drop p.2.length = [] :=
        List.drop_eq_nil_of_le (by simp)
      rw [hdnil, List.nil_append, List.length_map, Nat.sub_self, List.drop_zero] at h1
      have hsub : p.2.length + (rest.flatMap (fun p => p.2)).length - p.2.length =
          (rest.flatMap (fun p => p.2)).length := by omega
      rwa [hsub] at h1
    have hrec := ih (pre ++ [{ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                               start := UScalar.ofNatCore off (by have := hcond.1; scalar_tac)
                               len := UScalar.ofNatCore p.2.length (by have := hcond.2; scalar_tac) }])
      (off + p.2.length) (by omega) hraw_rest (by omega)
    obtain ⟨hres2, hres1len, hres_pre, hres_rest⟩ := hrec
    simp only [List.length_append, List.length_singleton] at hres1len
    refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro j hj
      have := hres_pre j (by simp; omega)
      simpa [List.getElem_append_left hj] using this
    · intro j hj
      cases j with
      | zero =>
        have hget := hres_pre pre.length (by simp)
        simp only [Nat.add_zero]
        have hpe : (pre ++ [{ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                              start := UScalar.ofNatCore off (by have := hcond.1; scalar_tac)
                              len := UScalar.ofNatCore p.2.length (by have := hcond.2; scalar_tac) }])[pre.length]'(by simp) =
            { code := (⟨UInt8.toBitVec p.1⟩ : U8)
              start := UScalar.ofNatCore off (by have := hcond.1; scalar_tac)
              len := UScalar.ofNatCore p.2.length (by have := hcond.2; scalar_tac) } := by
          simp
        rw [hpe] at hget
        refine ⟨_, hget, ?_⟩
        simp only [UScalar.ofNatCore_val_eq, List.getElem_cons_zero]
        refine ⟨trivial, by omega, trivial, ?_⟩
        have h1 := congrArg (List.take p.2.length) hraw
        rw [List.take_take, Nat.min_eq_left (by omega)] at h1
        conv_rhs at h1 => rw [List.map_append, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hsl : raw.slice off (off + p.2.length) = (raw.drop off).take p.2.length := by
          simp [List.slice]
        rw [hsl, h1, List.map_map]
        conv_rhs => rw [← List.map_id p.2]
        apply List.map_congr_left; intro x _; rfl
      | succ j' =>
        have hrec_j := hres_rest j' (by simp at hj; omega)
        have hidx : (pre ++ [({ code := (⟨UInt8.toBitVec p.1⟩ : U8)
                                start := UScalar.ofNatCore off (by have := hcond.1; scalar_tac)
                                len := UScalar.ofNatCore p.2.length (by have := hcond.2; scalar_tac) } : dhcp.OptionEntry)]).length + j' =
            pre.length + (j' + 1) := by simp; omega
        rw [hidx] at hrec_j
        exact hrec_j

/-- Helper: properties of `pairs`, `entries`, `rawVals`, and `targetMessage` constructed by `translatedEncoder`. -/
private theorem encoder_target_eq (m : Dhcp.Message)
    (hres : m.reservedFlags.toNat < 32768)
    (hch : m.chaddr.length = 16)
    (hopt0 : m.opts 0 = none) (hopt255 : m.opts 255 = none)
    (hsname_le : (match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 63)
    (hfile_le : (match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 127)
    (hvals_le : (((Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))).flatMap (fun p => p.2)).map
      (fun x => (⟨UInt8.toBitVec x⟩ : U8))).length ≤ 65507)
    (hent_le : (buildEntries (Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))) ([], 0)).1.length ≤ 254) :
    let ov : dhcp.Overload :=
      match m.file, m.sname with
      | .options, .options => .Both | .options, .text _ => .File
      | .text _, .options => .Sname | .text _, .text _ => .None
    let snameBytes : List U8 := match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    let fileBytes : List U8 := match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    let pairs := Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))
    let rawVals := (pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
    let entries := (buildEntries pairs ([], 0)).1
    let hdr : dhcp.Header := {
      op := match m.op with | .bootRequest => 1#u8 | .bootReply => 2#u8
      htype := (⟨UInt8.toBitVec m.htype⟩ : U8)
      hlen := (⟨UInt8.toBitVec m.hlen⟩ : U8)
      hops := (⟨UInt8.toBitVec m.hops⟩ : U8)
      xid := (⟨UInt32.toBitVec m.xid⟩ : U32)
      secs := (⟨UInt16.toBitVec m.secs⟩ : U16)
      flags := UScalar.ofNatCore ((if m.broadcast then 32768 else 0) + m.reservedFlags.toNat)
        (by split <;> scalar_tac)
      ciaddr := (⟨UInt32.toBitVec m.ciaddr⟩ : U32)
      yiaddr := (⟨UInt32.toBitVec m.yiaddr⟩ : U32)
      siaddr := (⟨UInt32.toBitVec m.siaddr⟩ : U32)
      giaddr := (⟨UInt32.toBitVec m.giaddr⟩ : U32)
    }
    let fixed : dhcp.Fixed := {
      header := hdr
      chaddr := Array.make 16#usize (m.chaddr.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))) (by simp [hch])
      overload := ov
    }
    let snameSl : Slice U8 := Slice.from snameBytes (Nat.le_trans hsname_le (by scalar_tac))
    let fileSl : Slice U8 := Slice.from fileBytes (Nat.le_trans hfile_le (by scalar_tac))
    let optSl : Slice dhcp.OptionEntry := Slice.from entries (Nat.le_trans hent_le (by scalar_tac))
    let valSl : Slice U8 := Slice.from rawVals (Nat.le_trans hvals_le (by scalar_tac))
    targetMessage fixed snameSl fileSl optSl valSl = m ∧
    (∀ j (hj : j < entries.length), (entries[j]'hj).code ≠ 0#u8 ∧ (entries[j]'hj).code ≠ 255#u8) ∧
    (entries.map (·.code)).Nodup ∧
    (∀ j (hj : j < entries.length), (entries[j]'hj).start.val + (entries[j]'hj).len.val ≤ rawVals.length) := by
  intro ov snameBytes fileBytes pairs rawVals entries hdr fixed snameSl fileSl optSl valSl
  have hpairs_len : (pairs.flatMap (fun p => p.2)).length ≤ 65507 := by
    simpa [rawVals] using hvals_le
  have hbe := buildEntries_spec pairs [] 0 rawVals (by omega)
    (by simp [rawVals]) (by simp [rawVals])
  obtain ⟨_, hent_len_eq, -, hent_get?⟩ := hbe
  simp only [List.length_nil, Nat.zero_add] at hent_len_eq hent_get?
  have hent_get : ∀ j (hj : j < pairs.length),
      let e := entries[j]'(by rw [hent_len_eq]; exact hj)
      e.code = (⟨UInt8.toBitVec (pairs[j]'hj).1⟩ : U8) ∧
      e.start.val + e.len.val ≤ rawVals.length ∧
      e.len.val = (pairs[j]'hj).2.length ∧
      (rawVals.slice e.start.val (e.start.val + e.len.val)).map ofW = (pairs[j]'hj).2 := by
    intro j hj
    obtain ⟨e, he?, hprops⟩ := hent_get? j hj
    have hlt : j < entries.length := by rw [hent_len_eq]; exact hj
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at he?
    rw [← he?] at hprops; exact hprops
  have hpairs_mem : ∀ p, p ∈ pairs ↔ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ m.opts p.1 = some p.2 := by
    intro ⟨c, v⟩
    simp only [pairs, List.mem_filterMap, Option.map_eq_some_iff]
    constructor
    · rintro ⟨c', hc', v', hv', heq⟩
      injection heq with hc_eq hv_eq
      subst hc_eq hv_eq
      have ⟨h0, h255⟩ := (mem_allCodes_iff c').mp hc'
      exact ⟨h0, h255, hv'⟩
    · rintro ⟨h0, h255, hv⟩
      exact ⟨c, (mem_allCodes_iff c).mpr ⟨h0, h255⟩, v, hv, rfl⟩
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    have hsub : ∀ l : List UInt8, l.Nodup →
        ((l.filterMap (fun c => (m.opts c).map (fun v => (c, v)))).map Prod.fst).Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons c rest ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        cases hm : m.opts c with
        | none => simp [ih hnd.2]
        | some v =>
          simp only [Option.map_some, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨⟨c', v'⟩, hp, rfl⟩ := hmem
          rw [List.mem_filterMap] at hp
          obtain ⟨c'', hc'', hmap⟩ := hp
          cases hm' : m.opts c'' with
          | none => simp [hm'] at hmap
          | some v'' =>
            simp only [hm', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            exact hnd.1 (hmap.1 ▸ hc'')
    exact hsub Dhcp.allCodes allCodes_nodup'
  have hent_codes : entries.map (·.code) = pairs.map (fun p => (⟨UInt8.toBitVec p.1⟩ : U8)) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map]; exact hent_len_eq
    · intro j hj1 hj2
      simp only [List.length_map] at hj1 hj2
      simp only [List.getElem_map]
      exact (hent_get j hj2).1
  have hent_nodup : (entries.map (·.code)).Nodup := by
    have hmap : pairs.map (fun p => (⟨UInt8.toBitVec p.1⟩ : U8)) =
        (pairs.map Prod.fst).map (fun c => (⟨UInt8.toBitVec c⟩ : U8)) := by simp [List.map_map]
    rw [hent_codes, hmap]
    exact hpairs_nd.map (fun a b h => by have := congrArg ofW h; exact this)
  have hent_ne : ∀ j (hj : j < entries.length), (entries[j]'hj).code ≠ 0#u8 ∧ (entries[j]'hj).code ≠ 255#u8 := by
    intro j hj
    have hj' : j < pairs.length := by rw [← hent_len_eq]; exact hj
    have hc := (hent_get j hj').1
    have hpm := (hpairs_mem (pairs[j]'hj')).mp (List.getElem_mem hj')
    rw [hc]
    exact ⟨fun h => hpm.1 (congrArg ofW h), fun h => hpm.2.1 (congrArg ofW h)⟩
  have hent_bnd : ∀ j (hj : j < entries.length), (entries[j]'hj).start.val + (entries[j]'hj).len.val ≤ rawVals.length := by
    intro j hj; exact (hent_get j (by rw [← hent_len_eq]; exact hj)).2.1
  have hround : ∀ l : List UInt8, (l.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))).map ofW = l := by
    intro l; rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left; intro x _; rfl
  have hu32_rt : ∀ x : UInt32, UInt32.ofNat (⟨UInt32.toBitVec x⟩ : U32).val = x := by
    intro x
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat x.toNat).toNat = x.toNat
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt x.toNat_lt
  have hu16_rt : ∀ x : UInt16, UInt16.ofNat (⟨UInt16.toBitVec x⟩ : U16).val = x := by
    intro x
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt16.ofNat x.toNat).toNat = x.toNat
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt x.toNat_lt
  refine ⟨?_, hent_ne, hent_nodup, hent_bnd⟩
  -- Prove targetMessage = m field by field!
  cases m with
  | mk op htype hlen hops xid secs broadcast reservedFlags ciaddr yiaddr siaddr giaddr chaddr sname file opts =>
    unfold targetMessage
    simp only [fixed, hdr, snameSl, fileSl, optSl, valSl, Slice.from_val, Array.make_val]
    congr 1
    · cases op <;> rfl
    · exact hu32_rt xid
    · exact hu16_rt secs
    · cases broadcast
      · simp [UScalar.ofNatCore_val_eq]; omega
      · simp [UScalar.ofNatCore_val_eq]
    · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UScalar.ofNatCore_val_eq]
      change (UInt16.ofNat (((if broadcast = true then 32768 else 0) + reservedFlags.toNat) % 32768)).toNat = reservedFlags.toNat
      rw [UInt16.toNat_ofNat']
      dsimp only at hres
      cases broadcast <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · rw [Nat.mod_eq_of_lt hres, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (32768 + reservedFlags.toNat) % 32768 = reservedFlags.toNat := by omega
        rw [hmod, Nat.mod_eq_of_lt (by omega)]
    · exact hu32_rt ciaddr
    · exact hu32_rt yiaddr
    · exact hu32_rt siaddr
    · exact hu32_rt giaddr
    · exact hround chaddr
    · cases file <;> cases sname <;> simp [ov, ovOf, Dhcp.usesSname, Dhcp.Overload.usesSname, snameBytes, wire, hround]
    · cases file <;> cases sname <;> simp [ov, ovOf, Dhcp.usesFile, Dhcp.Overload.usesFile, fileBytes, wire, hround]
    · funext c
      by_cases hc : c = 0 ∨ c = 255
      · have hnone_m : opts c = none := by rcases hc with rfl | rfl <;> assumption
        rw [hnone_m]
        have hfind_none : entries.find? (fun e => ofW e.code == c) = none := by
          rw [List.find?_eq_none]
          intro e he
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have ⟨h0, h255⟩ := hent_ne j hj
          simp only [beq_iff_eq]
          intro hceq
          rcases hc with rfl | rfl
          · exact h0 ((ofW_eq _ 0).mp hceq)
          · exact h255 ((ofW_eq _ 255).mp hceq)
        simp [hfind_none]
      · push Not at hc
        cases hm : opts c with
        | none =>
          have hfind_none : entries.find? (fun e => ofW e.code == c) = none := by
            rw [List.find?_eq_none]
            intro e he
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            have hj' : j < pairs.length := by rw [← hent_len_eq]; exact hj
            have hc_e := (hent_get j hj').1
            simp only [beq_iff_eq]
            intro hceq
            rw [hc_e, ofW_toW] at hceq
            have hpm := (hpairs_mem (pairs[j]'hj')).mp (List.getElem_mem hj')
            dsimp only at hpm
            rw [hceq, hm] at hpm; cases hpm.2.2
          simp [hfind_none]
        | some v =>
          have hmem_p : (c, v) ∈ pairs := (hpairs_mem (c, v)).mpr ⟨hc.1, hc.2, hm⟩
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_p
          have hj_e : j < entries.length := by rw [hent_len_eq]; exact hj
          have ⟨hc_j, _, _, hbytes_j⟩ := hent_get j hj
          have hfind_some : entries.find? (fun e => ofW e.code == c) = some (entries[j]'hj_e) := by
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by rw [hc_j, ofW_toW, hj_eq]; simp, j, hj_e, rfl, fun j' hj' => ?_⟩
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
            intro hceq
            have hj'p : j' < pairs.length := by rw [← hent_len_eq]; omega
            have hc_j' := (hent_get j' hj'p).1
            rw [hc_j', ofW_toW] at hceq
            have hnd := hpairs_nd; rw [List.nodup_iff_injective_getElem] at hnd
            have hfst : (pairs[j']'hj'p).1 = (pairs[j]'hj).1 := by rw [hceq, hj_eq]
            have := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa using hfst)
            simp at this; omega
          rw [hfind_some, Option.map_some]
          congr 1
          have : entryBytes (entries[j]'hj_e) (Slice.from rawVals (Nat.le_trans hvals_le (by scalar_tac))) =
              (rawVals.slice (entries[j]'hj_e).start.val ((entries[j]'hj_e).start.val + (entries[j]'hj_e).len.val)).map ofW := by
            simp [entryBytes]
          rw [this, hbytes_j, hj_eq]

/-- `translatedEncoder` satisfies `Dhcp.EncoderCorrect`:
1. Soundness: every payload it returns conforms to `m`.
2. Completeness: for every message `m` with at least one conforming wire encoding,
   `translatedEncoder m` returns `some b`. -/
theorem encoder_correct : Dhcp.EncoderCorrect translatedEncoder := by
  constructor
  · -- Soundness
    intro m b hsome
    unfold translatedEncoder at hsome
    dsimp only at hsome
    set ov : dhcp.Overload :=
      match m.file, m.sname with
      | .options, .options => .Both | .options, .text _ => .File
      | .text _, .options => .Sname | .text _, .text _ => .None
    set snameBytes : List U8 := match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    set fileBytes : List U8 := match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    set pairs := Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))
    set rawVals := (pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
    set entries := (buildEntries pairs ([], 0)).1
    by_cases h : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
        m.opts 0 = none ∧ m.opts 255 = none ∧
        snameBytes.length ≤ 63 ∧ fileBytes.length ≤ 127 ∧
        rawVals.length ≤ 65507 ∧ entries.length ≤ 254
    · change (if h' : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
          m.opts 0 = none ∧ m.opts 255 = none ∧
          snameBytes.length ≤ 63 ∧ fileBytes.length ≤ 127 ∧
          rawVals.length ≤ 65507 ∧ entries.length ≤ 254 then _ else none) = some b at hsome
      rw [dite_eq_left_of_eq_true (eq_true h)] at hsome
      set hdr : dhcp.Header := {
        op := match m.op with | .bootRequest => 1#u8 | .bootReply => 2#u8
        htype := (⟨UInt8.toBitVec m.htype⟩ : U8)
        hlen := (⟨UInt8.toBitVec m.hlen⟩ : U8)
        hops := (⟨UInt8.toBitVec m.hops⟩ : U8)
        xid := (⟨UInt32.toBitVec m.xid⟩ : U32)
        secs := (⟨UInt16.toBitVec m.secs⟩ : U16)
        flags := UScalar.ofNatCore ((if m.broadcast then 32768 else 0) + m.reservedFlags.toNat)
          (by have := h.1; split <;> scalar_tac)
        ciaddr := (⟨UInt32.toBitVec m.ciaddr⟩ : U32)
        yiaddr := (⟨UInt32.toBitVec m.yiaddr⟩ : U32)
        siaddr := (⟨UInt32.toBitVec m.siaddr⟩ : U32)
        giaddr := (⟨UInt32.toBitVec m.giaddr⟩ : U32)
      }
      set fixed : dhcp.Fixed := {
        header := hdr
        chaddr := Array.make 16#usize (m.chaddr.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))) (by simp [h.2.1])
        overload := ov
      }
      set snameSl : Slice U8 := Slice.from snameBytes (Nat.le_trans h.2.2.2.2.1 (by scalar_tac))
      set fileSl : Slice U8 := Slice.from fileBytes (Nat.le_trans h.2.2.2.2.2.1 (by scalar_tac))
      set optSl : Slice dhcp.OptionEntry := Slice.from entries (Nat.le_trans h.2.2.2.2.2.2.2 (by scalar_tac))
      set valSl : Slice U8 := Slice.from rawVals (Nat.le_trans h.2.2.2.2.2.2.1 (by scalar_tac))
      set outSl : Slice U8 := Slice.from (List.replicate 65507 0#u8) (by rw [List.length_replicate]; scalar_tac)
      change (match Result.match (dhcp.encode_message fixed snameSl fileSl optSl valSl outSl) with
        | MatchResult.ok (core.result.Result.Ok len, out') =>
            some ((out'.val.take len.val).map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
        | _ => none) = some b at hsome
      cases hm : (dhcp.encode_message fixed snameSl fileSl optSl valSl outSl).match with
      | ok res =>
        rcases res with ⟨r, out'⟩
        cases r with
        | Err e => rw [hm] at hsome; cases hsome
        | Ok len =>
          rw [hm] at hsome
          simp only [Option.some.injEq] at hsome
          subst b
          have hok : dhcp.encode_message fixed snameSl fileSl optSl valSl outSl = ok (.Ok len, out') :=
            Result.match.isOk.mp hm
          have hsound := encode_message_sound fixed snameSl fileSl optSl valSl outSl out' len hok
          have ⟨htgt, _, _, _⟩ := encoder_target_eq m h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
          rw [htgt] at hsound
          exact hsound.2.2.2.2.1
      | vis _ _ => rw [hm] at hsome; cases hsome
      | div => rw [hm] at hsome; cases hsome
    · change (if h' : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
          m.opts 0 = none ∧ m.opts 255 = none ∧
          snameBytes.length ≤ 63 ∧ fileBytes.length ≤ 127 ∧
          rawVals.length ≤ 65507 ∧ entries.length ≤ 254 then _ else none) = some b at hsome
      rw [dite_eq_right_of_eq_false (eq_false h)] at hsome; cases hsome
  · -- Completeness
    intro m ⟨b, hconf⟩
    obtain ⟨ov, os, fs, ss, hb240, hb65, hhlen, hres, hch, hos255, hfs255, hss255,
      hos_cost, hfs_cost, hss_cost, hov_os, hfu_m, hfn_m, hsu_m, hsn_m,
      hopts_eq, ⟨t53, ⟨v53, hm53, hdec53⟩, hdir53⟩, hkind_all, hcross_nil⟩ := conforms_extract b m hconf
    -- Verify the guard conditions `h` of `translatedEncoder`
    have hopt0 : m.opts 0 = none := by
      rw [hopts_eq, collect_eq]
      have hf : (os ++ fs ++ ss).filter (fun p => p.1 == 0) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro p hp
        simp only [beq_iff_eq]
        rcases List.mem_append.mp hp with hp' | hps
        · rcases List.mem_append.mp hp' with hpo | hpf
          · exact (hos255 p hpo).1
          · exact (hfs255 p hpf).1
        · exact (hss255 p hps).1
      rw [hf]; rfl
    have hopt255 : m.opts 255 = none := by
      rw [hopts_eq, collect_eq]
      have hf : (os ++ fs ++ ss).filter (fun p => p.1 == 255) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro p hp
        simp only [beq_iff_eq]
        rcases List.mem_append.mp hp with hp' | hps
        · rcases List.mem_append.mp hp' with hpo | hpf
          · exact (hos255 p hpo).2.1
          · exact (hfs255 p hpf).2.1
        · exact (hss255 p hps).2.1
      rw [hf]; rfl
    have hsname_le : (match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 63 := by
      cases hsu : Dhcp.usesSname ov with
      | true => rw [hsu_m hsu]; simp
      | false => obtain ⟨t, ht, htl, _⟩ := hsn_m hsu; rw [ht]; simp [htl]
    have hfile_le : (match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 127 := by
      cases hfu : Dhcp.usesFile ov with
      | true => rw [hfu_m hfu]; simp
      | false => obtain ⟨t, ht, htl, _⟩ := hfn_m hfu; rw [ht]; simp [htl]
    -- Total minTlvCost across pairs ≤ 65507 (hence rawVals.length ≤ 65507 too!)
    set pairs := Dhcp.allCodes.filterMap (fun c => (m.opts c).map (fun v => (c, v)))
    have hpairs_cost : (pairs.map (fun p => minTlvCost p.2.length)).sum ≤ 65507 := by
      have hall255 : ∀ p ∈ os ++ fs ++ ss, p.2.length ≤ 255 := by
        intro p hp
        rcases List.mem_append.mp hp with hp' | hps
        · rcases List.mem_append.mp hp' with hpo | hpf
          · exact (hos255 p hpo).2.2
          · exact (hfs255 p hpf).2.2.2
        · exact (hss255 p hps).2.2.2
      have hpairs_nd : (pairs.map Prod.fst).Nodup := by
        have hsub : ∀ l : List UInt8, l.Nodup →
            ((l.filterMap (fun c => (m.opts c).map (fun v => (c, v)))).map Prod.fst).Nodup := by
          intro l; induction l with
          | nil => intro _; simp
          | cons c rest ih =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.filterMap_cons]
            cases hm : m.opts c with
            | none => simp [ih hnd.2]
            | some v =>
              simp only [Option.map_some, List.map_cons, List.nodup_cons]
              refine ⟨?_, ih hnd.2⟩
              intro hmem; rw [List.mem_map] at hmem
              obtain ⟨⟨c', v'⟩, hp, rfl⟩ := hmem
              rw [List.mem_filterMap] at hp
              obtain ⟨c'', hc'', hmap⟩ := hp
              cases hm' : m.opts c'' with
              | none => simp [hm'] at hmap
              | some v'' =>
                simp only [hm', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
                exact hnd.1 (hmap.1 ▸ hc'')
        exact hsub Dhcp.allCodes allCodes_nodup'
      have h1 : (pairs.map (fun p => minTlvCost p.2.length)).sum ≤
          ((pairs.map Prod.fst).map (codeCost (os ++ fs ++ ss))).sum := by
        rw [List.map_map]
        suffices ∀ l : List (UInt8 × Dhcp.Bytes),
            (∀ p ∈ l, Dhcp.collect (os ++ fs ++ ss) p.1 = some p.2) →
            (l.map (fun p => minTlvCost p.2.length)).sum ≤
              (l.map (fun p => codeCost (os ++ fs ++ ss) p.1)).sum by
          apply this pairs
          intro ⟨c, v⟩ hp
          rw [List.mem_filterMap] at hp
          obtain ⟨c', _, hmap⟩ := hp
          cases hm : m.opts c' with
          | none => simp [hm] at hmap
          | some v' =>
            simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rw [← hopts_eq, ← hmap.1, ← hmap.2]; exact hm
        intro l; induction l with
        | nil => intro _; simp
        | cons p rest ih =>
          intro h
          have hc := minTlvCost_le_codeCost (os ++ fs ++ ss) p.1 p.2 hall255 (h p List.mem_cons_self)
          have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
          simp only [List.map_cons, List.sum_cons]; omega
      have h2 := sum_codeCost_le_total _ hpairs_nd (os ++ fs ++ ss)
      simp only [List.map_append, List.sum_append] at h2
      have hf_le127 : (fs.map (fun p => p.2.length + 2)).sum ≤ 127 := by
        split at hfs_cost
        · exact hfs_cost
        · rw [hfs_cost]; simp
      have hs_le63 : (ss.map (fun p => p.2.length + 2)).sum ≤ 63 := by
        split at hss_cost
        · exact hss_cost
        · rw [hss_cost]; simp
      omega
    have hvals_le : ((pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))).length ≤ 65507 := by
      rw [List.length_map]
      have hflat_le : (pairs.flatMap (fun p => p.2)).length ≤ (pairs.map (fun p => minTlvCost p.2.length)).sum := by
        induction pairs with
        | nil => simp
        | cons p rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          have := minTlvCost_ge p.2.length; omega
      omega
    have hpairs_len254 : pairs.length ≤ 254 := by
      have h1 : pairs.length ≤ Dhcp.allCodes.length := List.length_filterMap_le _ _
      have h2 := allCodes_length
      omega
    have hbe_len : (buildEntries pairs ([], 0)).1.length = pairs.length := by
      have hbe := buildEntries_spec pairs [] 0 ((pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8)))
        (by simpa using hvals_le) (by simp) (by simp)
      obtain ⟨_, hlen_eq, _, _⟩ := hbe
      simpa using hlen_eq
    have hent_le : (buildEntries pairs ([], 0)).1.length ≤ 254 := by omega
    -- Unfold translatedEncoder and enter the `if` true branch
    unfold translatedEncoder
    dsimp only
    have hguard : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
        m.opts 0 = none ∧ m.opts 255 = none ∧
        (match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 63 ∧
        (match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []).length ≤ 127 ∧
        ((pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))).length ≤ 65507 ∧
        (buildEntries pairs ([], 0)).1.length ≤ 254 :=
      ⟨hres, hch, hopt0, hopt255, hsname_le, hfile_le, hvals_le, hent_le⟩
    set ov_r : dhcp.Overload :=
      match m.file, m.sname with
      | .options, .options => .Both | .options, .text _ => .File
      | .text _, .options => .Sname | .text _, .text _ => .None
    set snameBytes : List U8 := match m.sname with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    set fileBytes : List U8 := match m.file with | .text t => t.map (fun x => (⟨UInt8.toBitVec x⟩ : U8)) | .options => []
    set rawVals := (pairs.flatMap (fun p => p.2)).map (fun x => (⟨UInt8.toBitVec x⟩ : U8))
    set entries := (buildEntries pairs ([], 0)).1
    set hdr : dhcp.Header := {
      op := match m.op with | .bootRequest => 1#u8 | .bootReply => 2#u8
      htype := (⟨UInt8.toBitVec m.htype⟩ : U8)
      hlen := (⟨UInt8.toBitVec m.hlen⟩ : U8)
      hops := (⟨UInt8.toBitVec m.hops⟩ : U8)
      xid := (⟨UInt32.toBitVec m.xid⟩ : U32)
      secs := (⟨UInt16.toBitVec m.secs⟩ : U16)
      flags := UScalar.ofNatCore ((if m.broadcast then 32768 else 0) + m.reservedFlags.toNat)
        (by split <;> scalar_tac)
      ciaddr := (⟨UInt32.toBitVec m.ciaddr⟩ : U32)
      yiaddr := (⟨UInt32.toBitVec m.yiaddr⟩ : U32)
      siaddr := (⟨UInt32.toBitVec m.siaddr⟩ : U32)
      giaddr := (⟨UInt32.toBitVec m.giaddr⟩ : U32)
    }
    set fixed : dhcp.Fixed := {
      header := hdr
      chaddr := Array.make 16#usize (m.chaddr.map (fun x => (⟨UInt8.toBitVec x⟩ : U8))) (by simp [hch])
      overload := ov_r
    }
    set snameSl : Slice U8 := Slice.from snameBytes (Nat.le_trans hsname_le (by scalar_tac))
    set fileSl : Slice U8 := Slice.from fileBytes (Nat.le_trans hfile_le (by scalar_tac))
    set optSl : Slice dhcp.OptionEntry := Slice.from entries (Nat.le_trans hent_le (by scalar_tac))
    set valSl : Slice U8 := Slice.from rawVals (Nat.le_trans hvals_le (by scalar_tac))
    set outSl : Slice U8 := Slice.from (List.replicate 65507 0#u8) (by rw [List.length_replicate]; scalar_tac)
    have hopt_val : optSl.val = entries := Slice.from_val _ _
    have hval_val : valSl.val = rawVals := Slice.from_val _ _
    have hopt_get : ∀ j (hj : j < optSl.val.length), optSl.val[j]'hj = entries[j]'(by rw [← hopt_val]; exact hj) := by
      intro j hj; simp [hopt_val]
    obtain ⟨htgt, hent_ne, hent_nodup, hent_bnd⟩ :=
      encoder_target_eq m hres hch hopt0 hopt255 hsname_le hfile_le hvals_le hent_le
    -- Show ovOf ov_r = ov
    have hov_r_eq : ovOf ov_r = ov := by
      have hfu_eq : Dhcp.usesFile (ovOf ov_r) = Dhcp.usesFile ov := by
        cases hfu : Dhcp.usesFile ov with
        | true => dsimp only [ov_r]; rw [hfu_m hfu]; cases m.sname <;> rfl
        | false => obtain ⟨_, hf, _, _⟩ := hfn_m hfu; dsimp only [ov_r]; rw [hf]; cases m.sname <;> rfl
      have hsu_eq : Dhcp.usesSname (ovOf ov_r) = Dhcp.usesSname ov := by
        cases hsu : Dhcp.usesSname ov with
        | true => dsimp only [ov_r]; rw [hsu_m hsu]; cases m.file <;> rfl
        | false => obtain ⟨_, hs, _, _⟩ := hsn_m hsu; dsimp only [ov_r]; rw [hs]; cases m.file <;> rfl
      cases ov with
      | none =>
        cases hov_f : ov_r <;>
          simp [ovOf, Dhcp.usesFile, Dhcp.usesSname, Dhcp.Overload.usesFile, Dhcp.Overload.usesSname, hov_f] at hfu_eq hsu_eq ⊢
      | some o =>
        cases o <;> cases hov_f : ov_r <;>
          simp [ovOf, Dhcp.usesFile, Dhcp.usesSname, Dhcp.Overload.usesFile, Dhcp.Overload.usesSname, hov_f] at hfu_eq hsu_eq ⊢
    -- Build FixedInputsOk
    have hfix_ok : FixedInputsOk fixed snameSl fileSl outSl := by
      refine ⟨by simp only [outSl, Slice.from_val, List.length_replicate]; omega, ?_, ?_, ?_, ?_⟩
      · cases hop : m.op
        · exact Or.inl (by simp [fixed, hdr, hop])
        · exact Or.inr (by simp [fixed, hdr, hop])
      · exact hhlen
      · intro hns
        rw [hov_r_eq] at hns
        obtain ⟨t, ht, htl, htnul⟩ := hsn_m hns
        have hwire : wire snameSl = t := by
          simp only [wire, snameSl, Slice.from_val, snameBytes, ht, List.map_map]
          conv_rhs => rw [← List.map_id t]
          apply List.map_congr_left; intro x _; rfl
        exact ⟨by simpa [snameSl, snameBytes, ht] using htl, by rw [hwire]; exact htnul⟩
      · intro hnf
        rw [hov_r_eq] at hnf
        obtain ⟨t, ht, htl, htnul⟩ := hfn_m hnf
        have hwire : wire fileSl = t := by
          simp only [wire, fileSl, Slice.from_val, fileBytes, ht, List.map_map]
          conv_rhs => rw [← List.map_id t]
          apply List.map_congr_left; intro x _; rfl
        exact ⟨by simpa [fileSl, fileBytes, ht] using htl, by rw [hwire]; exact htnul⟩
    -- Helper: targetMessage.opts = m.opts on entries
    have hent_nodup' : (entries.map (·.code)).Nodup := hent_nodup
    have hent_ne' : ∀ j (hj : j < entries.length), (entries[j]'hj).code ≠ 0#u8 ∧ (entries[j]'hj).code ≠ 255#u8 := hent_ne
    have hent_bnd' : ∀ j (hj : j < entries.length), (entries[j]'hj).start.val + (entries[j]'hj).len.val ≤ rawVals.length := hent_bnd
    have hentry_is_opt : ∀ j (hj : j < entries.length),
        m.opts (ofW (entries[j]'hj).code) = some (entryBytes (entries[j]'hj) valSl) := by
      intro j hj
      have hfind : entries.find? (fun e => ofW e.code == ofW (entries[j]'hj).code) = some (entries[j]'hj) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp, j, hj, rfl, fun j' hj' => ?_⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq
        have hce := (ofW_eq _ _).mp heq
        have hnd := hent_nodup'; rw [List.nodup_iff_injective_getElem] at hnd
        have h1 := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa using hce)
        have h2 : j' = j := by simpa using congrArg Fin.val h1
        omega
      have h1 := congrFun (congrArg Dhcp.Message.opts htgt) (ofW (entries[j]'hj).code)
      simp only [targetMessage, Slice.from_val] at h1
      change (entries.find? (fun e => ofW e.code == ofW (entries[j]'hj).code)).map (fun e => entryBytes e valSl) =
          m.opts (ofW (entries[j]'hj).code) at h1
      rw [hfind, Option.map_some] at h1
      exact h1.symm
    -- Helper: if m.opts c = some v (c ≠ 0, 255), there is j < entries.length with code = c and entryBytes = v
    have hopt_to_entry : ∀ (c : UInt8) (v : Dhcp.Bytes), c ≠ 0 → c ≠ 255 → m.opts c = some v →
        ∃ (j : Nat) (hj : j < entries.length), (entries[j]'hj).code = (⟨UInt8.toBitVec c⟩ : U8) ∧
          entryBytes (entries[j]'hj) valSl = v := by
      intro c v hc0 hc255 hmc
      have h1 := congrFun (congrArg Dhcp.Message.opts htgt) c
      rw [hmc] at h1
      simp only [targetMessage, Slice.from_val] at h1
      change (entries.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e valSl) = some v at h1
      cases hf : entries.find? (fun e => ofW e.code == c) with
      | none => rw [hf] at h1; cases h1
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at h1
        rw [List.find?_eq_some_iff_getElem] at hf
        obtain ⟨hcb, j, hj, rfl, -⟩ := hf
        have hce : ofW (entries[j]'hj).code = c := by simpa using hcb
        refine ⟨j, hj, ?_, h1⟩
        apply UScalar.eq_of_val_eq
        exact congrArg UInt8.toNat hce
    -- Build OptionsValid
    have hval_ok : OptionsValid fixed optSl valSl := by
      refine ⟨by simpa [hopt_val] using hent_ne', by simpa [hopt_val] using hent_nodup', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hopt_get j hj, hval_val]
        exact hent_bnd' j (by rw [← hopt_val]; exact hj)
      · -- kind_ok
        intro j hj k hk
        have hj' : j < entries.length := by rw [← hopt_val]; exact hj
        rw [hopt_get j hj] at hk ⊢
        have hm := hentry_is_opt j hj'
        have ⟨h0, h255⟩ := hent_ne' j hj'
        have hmem : ofW (entries[j]'hj').code ∈ Dhcp.allCodes :=
          (mem_allCodes_iff _).mpr ⟨fun h => h0 ((ofW_eq _ 0).mp h), fun h => h255 ((ofW_eq _ 255).mp h)⟩
        exact hkind_all _ hmem _ k hm hk
      · -- has_53
        obtain ⟨j, hj, hc53, hv53⟩ := hopt_to_entry 53 v53 (by decide) (by decide) hm53
        have hc53' : (entries[j]'hj).code = 53#u8 := hc53
        have hj_o : j < optSl.val.length := by rw [hopt_val]; exact hj
        refine ⟨j, hj_o, t53, ?_, ?_, ?_⟩
        · rw [hopt_get j hj_o]; exact hc53'
        · rw [hopt_get j hj_o, hv53]; exact hdec53
        · cases hop : m.op with
          | bootRequest => simp [fixed, hdr, hop] at hdir53 ⊢; exact hdir53
          | bootReply => simp [fixed, hdr, hop] at hdir53 ⊢; exact hdir53.symm
      · -- ov_52
        have hno52_fs : Dhcp.collect fs 52 = none := by
          rw [collect_eq]
          have hf : fs.filter (fun p => p.1 == 52) = [] :=
            List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (hfs255 p hp).2.2.1)
          rw [hf]; rfl
        have hno52_ss : Dhcp.collect ss 52 = none := by
          rw [collect_eq]
          have hf : ss.filter (fun p => p.1 == 52) = [] :=
            List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (hss255 p hp).2.2.1)
          rw [hf]; rfl
        have hm52_eq : m.opts 52 = Dhcp.collect os 52 := by
          rw [hopts_eq, collect_append, collect_append, hno52_fs, hno52_ss, joinO_none_right, joinO_none_right]
        constructor
        · intro hnone j hj hc52
          have hj' : j < entries.length := by rw [← hopt_val]; exact hj
          have hm52 := hentry_is_opt j hj'
          have hc52' : (entries[j]'hj').code = 52#u8 := by rw [← hopt_get j hj]; exact hc52
          have h52eq : ofW (entries[j]'hj').code = 52 := by rw [hc52']; rfl
          rw [h52eq, hm52_eq] at hm52
          have hnone' : ov_r = .None := hnone
          have hov_none : ov = none := by rw [← hov_r_eq, hnone']; rfl
          unfold Dhcp.overloadOf at hov_os
          rw [hm52, hov_none] at hov_os; dsimp only at hov_os
          cases hd : Dhcp.Kind.overload.decode (entryBytes (entries[j]'hj') valSl) with
          | none => rw [hd] at hov_os; cases hov_os
          | some val => cases val <;> (rw [hd] at hov_os; cases hov_os)
        · intro hne
          have hv52 : m.opts 52 = some [ovByteVal ov_r] := by
            rw [hm52_eq]
            exact overloadOf_some_byte os ov_r hne (hov_r_eq.symm ▸ hov_os)
          obtain ⟨j, hj, hc52, hbv⟩ := hopt_to_entry 52 _ (by decide) (by decide) hv52
          have hc52' : (entries[j]'hj).code = 52#u8 := hc52
          have hj_o : j < optSl.val.length := by rw [hopt_val]; exact hj
          refine ⟨j, hj_o, ?_, ?_⟩
          · rw [hopt_get j hj_o]; exact hc52'
          · rw [hopt_get j hj_o, hbv]
            exact ovByteVal_eq ov_r
      · -- bcast_ok
        intro j hj hc28
        dsimp only
        have hj' : j < entries.length := by rw [← hopt_val]; exact hj
        have hm28 := hentry_is_opt j hj'
        have hc28' : (entries[j]'hj').code = 28#u8 := by rw [← hopt_get j hj]; exact hc28
        have h28eq : ofW (entries[j]'hj').code = 28 := by rw [hc28']; rfl
        rw [h28eq] at hm28
        have hdec28 := hkind_all 28 ((mem_allCodes_iff 28).mpr (by decide)) _ .addr hm28 rfl
        have h28_val : Dhcp.Kind.addr.decode (entryBytes (entries[j]'hj') valSl) =
            some (.addr (Dhcp.word32 (entryBytes (entries[j]'hj') valSl) 0)) := by
          unfold Dhcp.Kind.decode at hdec28 ⊢
          by_cases hl : Dhcp.Kind.addr.lengthOk (entryBytes (entries[j]'hj') valSl).length
          · simp [hl]
          · simp [hl] at hdec28
        have hmask_eq : (match Dhcp.collect (os ++ fs ++ ss) 1 with
            | some v => match Dhcp.Kind.subnetMask.decode v with | some (.addr x) => some x | _ => none
            | none => none) =
            (optSl.val.find? (fun e => e.code == 1#u8)).map (fun e => Dhcp.word32 (entryBytes e valSl) 0) := by
          rw [← hopts_eq]
          cases hm1 : m.opts 1 with
          | none =>
            have hf : entries.find? (fun e => e.code == 1#u8) = none := by
              rw [List.find?_eq_none]
              intro e he
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
              simp only [beq_iff_eq]; intro hc1
              have hmk := hentry_is_opt k hk
              rw [hc1] at hmk; change m.opts 1 = _ at hmk
              rw [hm1] at hmk; cases hmk
            simp [optSl, hf]
          | some v1 =>
            obtain ⟨k, hk, hc1, hvk⟩ := hopt_to_entry 1 v1 (by decide) (by decide) hm1
            have hc1' : (entries[k]'hk).code = 1#u8 := hc1
            have hdec1 := hkind_all 1 ((mem_allCodes_iff 1).mpr (by decide)) v1 .subnetMask hm1 rfl
            have h1_val : Dhcp.Kind.subnetMask.decode v1 = some (.addr (Dhcp.word32 v1 0)) := by
              unfold Dhcp.Kind.decode at hdec1 ⊢
              by_cases hlen : Dhcp.Kind.subnetMask.lengthOk v1.length
              · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec1 ⊢
                by_cases hok : (Dhcp.word32 v1 0 != 0 && (~~~Dhcp.word32 v1 0 &&& (~~~Dhcp.word32 v1 0 + 1)) == 0) = true
                · simp only [hok, ↓reduceIte]
                · simp [hok] at hdec1
              · simp [hlen] at hdec1
            have hf : entries.find? (fun e => e.code == 1#u8) = some (entries[k]'hk) := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by simp [hc1'], k, hk, rfl, fun k' hk' => ?_⟩
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro hc1''
              have hnd := hent_nodup'; rw [List.nodup_iff_injective_getElem] at hnd
              have h1 := @hnd ⟨k', by simp; omega⟩ ⟨k, by simp; omega⟩ (by simpa [hc1'] using hc1'')
              have h2 : k' = k := by simpa using congrArg Fin.val h1
              omega
            simp [optSl, hf, h1_val, hvk]
        unfold Dhcp.crossDeviations at hcross_nil
        dsimp only at hcross_nil
        rw [← hopts_eq, hm28] at hcross_nil
        dsimp only at hcross_nil
        rw [h28_val] at hcross_nil
        dsimp only at hcross_nil
        rw [← hopts_eq] at hmask_eq
        have hcross_mask :
            (if Dhcp.legalBroadcast
                ((optSl.val.find? (fun e => e.code == 1#u8)).map (fun e => Dhcp.word32 (entryBytes e valSl) 0))
                (Dhcp.word32 (entryBytes (entries[j]'hj') valSl) 0) = true
              then [] else [Dhcp.Deviation.badValue 28]) = [] := by
          rw [← hmask_eq]; exact hcross_nil
        by_contra hlb
        have hfalse : Dhcp.legalBroadcast ((optSl.val.find? (fun e => e.code == 1#u8)).map
            (fun e => Dhcp.word32 (entryBytes e valSl) 0))
            (Dhcp.word32 (entryBytes (entries[j]'hj') valSl) 0) = false := by
          rw [Bool.eq_false_iff]; rw [hopt_get j hj] at hlb; exact hlb
        simp [hfalse] at hcross_mask
      · -- cost_le
        obtain ⟨_, _, _, hget?⟩ := buildEntries_spec pairs [] 0 rawVals (by simpa [rawVals] using hvals_le)
          (by simp [rawVals]) (by simp [rawVals])
        have hmap_eq : entries.map (fun e => minTlvCost e.len.val) = pairs.map (fun p => minTlvCost p.2.length) := by
          apply List.ext_getElem
          · simp [hbe_len]
          · intro j hj1 hj2
            simp only [List.length_map] at hj1 hj2
            simp only [List.getElem_map]
            obtain ⟨e, he?, hprops⟩ := hget? j hj2
            simp only [List.length_nil, Nat.zero_add] at he?
            rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at he?
            rw [← he?] at hprops
            exact congrArg minTlvCost hprops.2.2.1
        simp only [optSl, Slice.from_val, hmap_eq]
        exact hpairs_cost
    -- Apply encode_message_complete!
    obtain ⟨len, out', hok⟩ := encode_message_complete fixed snameSl fileSl optSl valSl outSl
      (by simp only [outSl, Slice.from_val, List.length_replicate]) hfix_ok hval_ok ⟨b, htgt.symm ▸ hconf⟩
    change (if h' : m.reservedFlags.toNat < 32768 ∧ m.chaddr.length = 16 ∧
        m.opts 0 = none ∧ m.opts 255 = none ∧
        snameBytes.length ≤ 63 ∧ fileBytes.length ≤ 127 ∧
        rawVals.length ≤ 65507 ∧ entries.length ≤ 254 then _ else none).isSome = true
    rw [dite_eq_left_of_eq_true (eq_true hguard)]
    change (match Result.match (dhcp.encode_message fixed snameSl fileSl optSl valSl outSl) with
      | MatchResult.ok (core.result.Result.Ok len, out') =>
          some ((out'.val.take len.val).map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)))
      | _ => none).isSome = true
    rw [hok, Result.match.ok]
    rfl

end DhcpEncode
