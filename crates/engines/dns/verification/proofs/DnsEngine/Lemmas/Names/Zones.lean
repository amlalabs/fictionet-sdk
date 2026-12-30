import FictionetEngineDns
import Dns.Facts.Wire
import DnsEngine.Effect.DomainNames.CaseEqual
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Zones.Labels
import DnsEngine.Effect.Zones.Skip
import DnsEngine.Effect.Zones.SameLabel
import DnsEngine.Effect.Zones.SameName
import DnsEngine.Effect.Zones.Below
import DnsEngine.Lemmas.Names.Wire

/-! # The zone name walks against `rfc/dns`

Each walk is read through its effect relation (`DnsEffect.Zones.Labels`,
`Skip`, `SameLabel`, `SameName`, `Below`), over a valid name in wire form.

* `zones_labels_rfc`: `zones::labels` counts the labels of a valid name
  (RFC 1035 3.1).
* `zones_same_name_rfc`: on two valid uncompressed wire names,
  `zones::same_name` is `Dns.Name.Equiv`, the case-insensitive comparison
  (RFC 1035 2.3.3, RFC 4343 3).
* `zones_below_rfc`: on two valid uncompressed wire names, `zones::below` is
  `Dns.Name.AtOrBelow`, containment in the domain tree (RFC 1034 3.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsNameWire

namespace DnsEngineNames

/-- The labels walk over a valid name counts its labels. -/
theorem labels_walk (x : Slice Std.U8) :
    ∀ (n : Dns.Name) (here count : Std.Usize) (rest : Dns.Bytes),
      (∀ l ∈ n, Dns.Label.Valid l) → count.val + n.length ≤ Usize.max →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n ++ rest →
      ∃ res, DnsEffect.Zones.Labels x here count res ∧ res.val = count.val + n.length := by
  intro n
  induction n with
  | nil =>
    intro here count rest _ _ hx
    exact ⟨count, .root (at_root hx), by simp⟩
  | cons l ls ih =>
    intro here count rest hv hmax hx
    obtain ⟨tag, at_⟩ := at_label (hv l (List.mem_cons_self ..)) hx
    obtain ⟨next, hnext⟩ := usize_at (here.val + 1 + l.length) (by have := at_.fits; scalar_tac)
    obtain ⟨count', hcount'⟩ := usize_at (count.val + 1) (by simp only [List.length_cons] at hmax; omega)
    obtain ⟨res, walk, hres⟩ := ih next count' rest (fun a ha => hv a (List.mem_cons_of_mem _ ha))
      (by simp only [List.length_cons] at hmax; omega) (by rw [hnext]; exact at_.after)
    refine ⟨res, .label at_.read at_.nonzero (by have := at_.tag_val; omega) hcount' walk, ?_⟩
    simp only [List.length_cons]
    omega

/-- The skip walk over the first `m` labels of a valid name ends at the rest
of the name. -/
theorem skip_walk (x : Slice Std.U8) (nlim : Std.Usize) :
    ∀ (m : Nat) (n : Dns.Name) (here k : Std.Usize) (rest : Dns.Bytes),
      k.val + m = nlim.val → m ≤ n.length → (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n ++ rest →
      ∃ pos, DnsEffect.Zones.Skip x nlim here k pos ∧
        (x.val.drop pos.val).map u8ToByte = Dns.Name.flat (n.drop m) ++ rest := by
  intro m
  induction m with
  | zero =>
    intro n here k rest hkm _ _ hx
    exact ⟨here, .done (by omega), by simpa using hx⟩
  | succ m ih =>
    intro n here k rest hkm hle hv hx
    cases n with
    | nil => simp at hle
    | cons l ls =>
      obtain ⟨tag, at_⟩ := at_label (hv l (List.mem_cons_self ..)) hx
      obtain ⟨next, hnext⟩ := usize_at (here.val + 1 + l.length) (by have := at_.fits; scalar_tac)
      obtain ⟨k', hk'⟩ := usize_at (k.val + 1) (by scalar_tac)
      have hoct : message.octet x here = ok tag := by
        rw [DnsEffect.Message.octet_eq, at_.read]
        rfl
      obtain ⟨pos, walk, hdrop⟩ := ih ls next k' rest (by omega)
        (by simp only [List.length_cons] at hle; omega)
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) (by rw [hnext]; exact at_.after)
      exact ⟨pos, .label (by omega) hoct (by have := at_.tag_val; omega) hk' walk,
        by simpa using hdrop⟩

/-- `same_label` on two valid labels of one length is the spec's comparison of
their case-folded octets. -/
theorem same_label_canon (x y : Slice Std.U8) (here there : Std.Usize)
    (l1 l2 : Dns.Label) (ls1 ls2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hl1 : Dns.Label.Valid l1) (hl2 : Dns.Label.Valid l2) (heq_len : l1.length = l2.length)
    (hx : (x.val.drop here.val).map u8ToByte = Dns.Name.flat (l1 :: ls1) ++ r1)
    (hy : (y.val.drop there.val).map u8ToByte = Dns.Name.flat (l2 :: ls2) ++ r2) :
    ∃ b, zones.same_label x here y there = ok b ∧
      (b = true ↔ Dns.Label.canon l1 = Dns.Label.canon l2) := by
  obtain ⟨tx, ax⟩ := at_label hl1 hx
  obtain ⟨ty, ay⟩ := at_label hl2 hy
  obtain ⟨sx, hsxv⟩ : ∃ s : Slice Std.U8, s.val = (x.val.drop (here.val + 1)).take tx.val :=
    ⟨Slice.from _ (by simp only [List.length_take, List.length_drop]; scalar_tac), Slice.from_val _ _⟩
  obtain ⟨sy, hsyv⟩ : ∃ s : Slice Std.U8, s.val = (y.val.drop (there.val + 1)).take tx.val :=
    ⟨Slice.from _ (by simp only [List.length_take, List.length_drop]; scalar_tac), Slice.from_val _ _⟩
  have hsx : sx.val.map u8ToByte = l1 := by rw [hsxv, ax.tag_val]; exact ax.label
  have hsy : sy.val.map u8ToByte = l2 := by rw [hsyv, ax.tag_val, heq_len]; exact ay.label
  refine ⟨_, (DnsEffect.Zones.same_label_effect x here y there _).mpr
    (.compare ax.read (by rw [ax.tag_val]; exact ax.fits)
      (by rw [ax.tag_val, heq_len]; exact ay.fits) hsxv hsyv
      (DnsEffect.DomainNames.case_equal_eq sx sy)), ?_⟩
  rw [DnsEffect.DomainNames.caseEqual_iff, ← canon_iff, hsx, hsy]
  exact Iff.rfl

/-- The same-name walk over two valid names in wire form is `Dns.Name.Equiv`. -/
theorem same_name_walk (x y : Slice Std.U8) :
    ∀ (n1 n2 : Dns.Name) (here there : Std.Usize) (r1 r2 : Dns.Bytes),
      (∀ l ∈ n1, Dns.Label.Valid l) → (∀ l ∈ n2, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n1 ++ r1 →
      (y.val.drop there.val).map u8ToByte = Dns.Name.flat n2 ++ r2 →
      ∃ b, DnsEffect.Zones.SameName x y here there b ∧ (b = true ↔ Dns.Name.Equiv n1 n2) := by
  intro n1
  induction n1 with
  | nil =>
    intro n2 here there r1 r2 _ hv2 hx hy
    have hx0 := at_root hx
    cases n2 with
    | nil => exact ⟨true, .root hx0 (at_root hy), by simp [Dns.Name.Equiv, Dns.Name.canon]⟩
    | cons l2 ls2 =>
      obtain ⟨ty, ay⟩ := at_label (hv2 l2 (List.mem_cons_self ..)) hy
      exact ⟨false, .differ hx0 ay.read ay.nonzero, by simp [Dns.Name.Equiv, Dns.Name.canon]⟩
  | cons l1 ls1 ih =>
    intro n2 here there r1 r2 hv1 hv2 hx hy
    have hl1 := hv1 l1 (List.mem_cons_self ..)
    obtain ⟨tx, ax⟩ := at_label hl1 hx
    cases n2 with
    | nil =>
      exact ⟨false, .differ ax.read (at_root hy) (fun h => ax.nonzero h.symm),
        by simp [Dns.Name.Equiv, Dns.Name.canon]⟩
    | cons l2 ls2 =>
      have hl2 := hv2 l2 (List.mem_cons_self ..)
      obtain ⟨ty, ay⟩ := at_label hl2 hy
      by_cases hlen : l1.length = l2.length
      · have htag : ty = tx := UScalar.eq_of_val_eq (by rw [ay.tag_val, ax.tag_val, hlen])
        have hreadY : y.val[there.val]? = some tx := htag ▸ ay.read
        obtain ⟨bl, hbl, hbl_iff⟩ :=
          same_label_canon x y here there l1 l2 ls1 ls2 r1 r2 hl1 hl2 hlen hx hy
        cases bl with
        | false =>
          refine ⟨false, .labelDiffer ax.read hreadY ax.nonzero hbl, ?_⟩
          constructor
          · intro hf; cases hf
          · intro heq
            simp [Dns.Name.Equiv, Dns.Name.canon] at heq
            exact absurd (hbl_iff.mpr heq.1) (by decide)
        | true =>
          obtain ⟨next, hnext⟩ := usize_at (here.val + 1 + l1.length) (by have := ax.fits; scalar_tac)
          obtain ⟨next', hnext'⟩ := usize_at (there.val + 1 + l1.length)
            (by have := ay.fits; scalar_tac)
          obtain ⟨r, walk, hr⟩ := ih ls2 next next' r1 r2
            (fun l hl => hv1 l (List.mem_cons_of_mem _ hl))
            (fun l hl => hv2 l (List.mem_cons_of_mem _ hl))
            (by rw [hnext]; exact ax.after) (by rw [hnext', hlen]; exact ay.after)
          refine ⟨r, .label ax.read hreadY ax.nonzero hbl
            (by have := ax.tag_val; omega) (by have := ax.tag_val; omega) walk, ?_⟩
          rw [hr]
          have hlc : Dns.Label.canon l1 = Dns.Label.canon l2 := hbl_iff.mp rfl
          simp [Dns.Name.Equiv, Dns.Name.canon, hlc]
      · have hne : ty ≠ tx := fun h => hlen (by rw [← ax.tag_val, ← ay.tag_val, h])
        refine ⟨false, .differ ax.read ay.read hne, ?_⟩
        constructor
        · intro hf; cases hf
        · intro heq
          simp [Dns.Name.Equiv, Dns.Name.canon] at heq
          have := congrArg List.length heq.1
          simp [Dns.Label.canon] at this
          exact absurd this hlen

/-- Octets that the same-name walk finds the same as a valid name are a valid
name of the same length. -/
theorem same_name_reads (x y : Slice Std.U8) :
    ∀ (n : Dns.Name) (here there : Std.Usize) (rest : Dns.Bytes), (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n ++ rest →
      DnsEffect.Zones.SameName x y here there true →
      ∃ (m : Dns.Name) (rest' : Dns.Bytes), (∀ l ∈ m, Dns.Label.Valid l) ∧ m.wireLength = n.wireLength ∧
        (y.val.drop there.val).map u8ToByte = Dns.Name.flat m ++ rest' := by
  intro n
  induction n with
  | nil =>
    intro here there rest _ hx walk
    cases walk with
    | root _ readY =>
      obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp readY
      exact ⟨[], _, by simp, rfl, by rw [List.drop_eq_getElem_cons inside, read]; rfl⟩
    | label read _ nonzero => exact absurd (Option.some.inj (read.symm.trans (at_root hx))) nonzero
  | cons l ls ih =>
    intro here there rest valid hx walk
    have hl := valid l (List.mem_cons_self ..)
    obtain ⟨tag, at_⟩ := at_label hl hx
    cases walk with
    | root read => exact absurd (Option.some.inj (at_.read.symm.trans read)) at_.nonzero
    | label read readY _ label skipX skipY walk =>
      obtain rfl := Option.some.inj (at_.read.symm.trans read)
      cases (DnsEffect.Zones.same_label_effect ..).mp label with
      | compare read' _ fitsY _ labelY =>
        obtain rfl := Option.some.inj (at_.read.symm.trans read')
        obtain ⟨m, rest', validM, length, after⟩ := ih _ _ rest (fun l hl => valid l (List.mem_cons_of_mem _ hl))
          (by rw [skipX, show here.val + tag.val + 1 = here.val + 1 + l.length by have := at_.tag_val; omega]; exact at_.after)
          walk
        obtain ⟨inside, readTag⟩ := List.getElem?_eq_some_iff.mp readY
        have one : ((y.val.drop (there.val + 1)).take tag.val).length = l.length := by
          have := at_.tag_val
          simp only [List.length_take, List.length_drop]
          have : y.val.length = y.length := rfl
          omega
        have tagByte : u8ToByte tag = tag.val.toUInt8 :=
          UInt8.toNat_inj.mp (by rw [u8ToByte_toNat, Dns.Wire.toUInt8_toNat (by scalar_tac)])
        have split : y.val.drop there.val =
            tag :: ((y.val.drop (there.val + 1)).take tag.val ++ y.val.drop (there.val + tag.val + 1)) := by
          rw [List.drop_eq_getElem_cons inside, readTag, show there.val + tag.val + 1 = there.val + 1 + tag.val by omega,
            ← List.drop_drop (i := tag.val), List.take_append_drop]
        rw [skipY] at after
        refine ⟨((y.val.drop (there.val + 1)).take tag.val).map u8ToByte :: m, rest', ?_, ?_, ?_⟩
        · rintro l' (_ | ⟨_, mem⟩)
          · unfold Dns.Label.Valid at hl ⊢; rwa [List.length_map, one]
          · exact validM l' mem
        · show _ + 1 + Dns.Name.wireLength m = _ + 1 + Dns.Name.wireLength ls
          rw [List.length_map, one, length]
        · rw [name_flat_cons, List.length_map, one, ← at_.tag_val, ← tagByte, split, List.map_cons, List.map_append, after]
          simp

/-- `zones::labels` reads the labels of a valid name in place: its label
count (RFC 1035 3.1). -/
theorem zones_labels_rfc (x : Slice Std.U8) (a : Std.Usize) (n : Dns.Name) (r : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n ++ r) :
    ∃ res, zones.labels x a = ok res ∧ res.val = n.length := by
  have hn : n.length ≤ Usize.max := by
    have := name_length_le hv; scalar_tac
  obtain ⟨res, walk, hres⟩ := labels_walk x n a 0#usize r hv.1 (by simp; omega) hx
  exact ⟨res, (DnsEffect.Zones.labels_effect x a res).mpr walk, by simpa using hres⟩

/-- RFC 1035 2.3.3, RFC 4343 3: on two valid uncompressed wire names in slices
`x` and `y`, `zones::same_name` returns `true` iff `Dns.Name.Equiv` holds
(case-insensitive ASCII comparison). -/
theorem zones_same_name_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, zones.same_name x a y b = ok res ∧ (res = true ↔ Dns.Name.Equiv n1 n2) := by
  obtain ⟨res, walk, hiff⟩ := same_name_walk x y n1 n2 a b r1 r2 hv1.1 hv2.1 hx hy
  exact ⟨res, (DnsEffect.Zones.same_name_effect x a y b res).mpr walk, hiff⟩

private theorem isSuffix_iff_drop {α : Type _} (o n : List α) :
    o.IsSuffix n ↔ o.length ≤ n.length ∧ n.drop (n.length - o.length) = o := by
  constructor
  · rintro ⟨pre, rfl⟩
    refine ⟨by simp, ?_⟩
    simp
  · rintro ⟨hle, heq⟩
    refine ⟨n.take (n.length - o.length), ?_⟩
    have htd := List.take_append_drop (n.length - o.length) n
    rwa [heq] at htd

/-- RFC 1034 3.1: on two valid uncompressed wire names, `zones::below` returns
`true` iff the first name is at or below the second in the domain tree
(`Dns.Name.AtOrBelow`). -/
theorem zones_below_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, zones.below x a y b = ok res ∧ (res = true ↔ Dns.Name.AtOrBelow n1 n2) := by
  have hn1 : n1.length ≤ Usize.max := by
    have := name_length_le hv1; scalar_tac
  have hn2 : n2.length ≤ Usize.max := by
    have := name_length_le hv2; scalar_tac
  obtain ⟨mine, wm, hminev⟩ := labels_walk x n1 a 0#usize r1 hv1.1 (by simp; omega) hx
  obtain ⟨theirs, wt, htheirsv⟩ := labels_walk y n2 b 0#usize r2 hv2.1 (by simp; omega) hy
  have lx := (DnsEffect.Zones.labels_effect x a mine).mpr wm
  have ly := (DnsEffect.Zones.labels_effect y b theirs).mpr wt
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at hminev htheirsv
  by_cases hlt : mine.val < theirs.val
  · refine ⟨false, (DnsEffect.Zones.below_effect x a y b false).mpr (.fewer lx ly hlt), ?_⟩
    constructor
    · intro hf; cases hf
    · intro hab
      rw [Dns.Name.AtOrBelow, isSuffix_iff_drop] at hab
      simp [Dns.Name.canon] at hab
      omega
  · have hle : n2.length ≤ n1.length := by omega
    obtain ⟨excess, hex⟩ := usize_at (mine.val - theirs.val) (by scalar_tac)
    obtain ⟨pos, ws, hpos_drop⟩ := skip_walk x excess (n1.length - n2.length) n1 a 0#usize r1
      (by simp only [show (0#usize).val = 0 from rfl]; omega) (by omega) hv1.1 hx
    have hskip := (DnsEffect.Zones.skip_effect x a excess pos).mpr ws
    obtain ⟨res, wn, hiff⟩ := same_name_walk x y (n1.drop (n1.length - n2.length)) n2 pos b r1 r2
      (fun l hl => hv1.1 l (List.mem_of_mem_drop hl)) hv2.1 hpos_drop hy
    have hsame := (DnsEffect.Zones.same_name_effect x pos y b res).mpr wn
    refine ⟨res, (DnsEffect.Zones.below_effect x a y b res).mpr
      (.compare lx ly (by omega) hex hskip hsame), ?_⟩
    rw [hiff, Dns.Name.AtOrBelow, isSuffix_iff_drop]
    simp only [Dns.Name.Equiv, Dns.Name.canon, List.length_map, List.map_drop, hle, true_and]

end DnsEngineNames
