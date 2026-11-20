import IpRustQueue6

/-! # A fragment that completes its packet (RFC 8200 4.5)

* `accumulated6`: the reassembly the spec makes of the new fragment
  (`Receive6.keep`, `ecnConflict`, `finish`, `finishTooLong`).
* `queue6_finish_front`: a fragment that passes `queue6`'s tests and
  completes its reassembly (`Finished`) goes to `finish6`, with the
  reassembly's row (held, not released), the end `n`, and the offset-zero
  record the spec finishes with.
* `first6_spec`: `first6` hands back a copy of that record's header.
* `fragment6_finishTooLong`: with the offset-zero headers the packet would
  pass 65,535 octets of payload or EMTU_R (`Receive6.finishTooLong`): the
  reassembly is given up and the walk ends.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Finish6

variable {B : Type} (bytes : B → List U8)

/-- The reassembly the spec makes at a Fragment header at `fp`, named by the
octet at `field`, of the packet `p` (of `limit` octets): the held one of its
key in `m1` with the fragment added, and the offset-zero record for offset
zero. -/
def accumulated6 (cfg : IpSpec.Config) (m1 : IpSpec.Machine) (p : List UInt8)
    (limit fp field : Nat) (group : Bool) : IpSpec.Reassembly :=
  IpSpec.accumulate m1.now (m1.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
    (IpSpec.zeroIf6 cfg p limit fp field group (IpSpec.piece6 p limit fp))

theorem accumulated6_fragments (cfg : IpSpec.Config) (m1 : IpSpec.Machine) (p : List UInt8)
    (limit fp field : Nat) (group : Bool) :
    (accumulated6 cfg m1 p limit fp field group).fragments =
      heldFrags6 m1 (IpSpec.key6 p fp) ++ [IpSpec.piece6 p limit fp] := by
  unfold accumulated6 IpSpec.accumulate heldFrags6
  cases m1.lookup (IpSpec.key6 p fp) <;> simp

theorem accumulated6_last (cfg : IpSpec.Config) (m1 : IpSpec.Machine) (p : List UInt8)
    (limit fp field : Nat) (group : Bool) :
    (accumulated6 cfg m1 p limit fp field group).last =
      IpSpec.FinalEnd ((m1.lookup (IpSpec.key6 p fp)).bind (·.last)) (IpSpec.piece6 p limit fp) := by
  unfold accumulated6 IpSpec.accumulate
  cases m1.lookup (IpSpec.key6 p fp) <;> simp

theorem accumulated6_zero (cfg : IpSpec.Config) (m1 : IpSpec.Machine) (p : List UInt8)
    (limit fp field : Nat) (group : Bool) :
    (accumulated6 cfg m1 p limit fp field group).zero =
      match IpSpec.zeroIf6 cfg p limit fp field group (IpSpec.piece6 p limit fp) with
      | some z => some z
      | none => (m1.lookup (IpSpec.key6 p fp)).bind (·.zero) := by
  unfold accumulated6 IpSpec.accumulate
  cases m1.lookup (IpSpec.key6 p fp) <;>
    cases IpSpec.zeroIf6 cfg p limit fp field group (IpSpec.piece6 p limit fp) <;> simp

/-- A complete reassembly whose fragments all end by octet 65535 ends there
too. -/
theorem complete_end_small {fragments : List IpSpec.Fragment} {n : Nat}
    (cover : ∀ pos, pos < n → ∃ f ∈ fragments, f.start ≤ pos ∧ pos < f.finish)
    (small : ∀ f ∈ fragments, f.finish ≤ 65535) : n ≤ 65535 := by
  by_contra big
  obtain ⟨f, hf, -, lt⟩ := cover 65535 (by omega)
  have := small f hf
  omega

/-- What `queue6` does with a fragment that passes its tests and completes
its reassembly (`Finished` with the end `n` and the offset-zero record `z`):
`finish6` on the reassembly's row, which is held and not released, with the
end `n`, the new offset-zero record if the fragment has offset zero, and a
record `zr` (the new one, else the one the row holds) that the spec reads as
`z`, at least a fixed header long and at most 65,575 octets (`Kept.zero6`),
naming its Fragment header at octet 6 or later inside it (`Kept.field6`). The
new row is the spec's `piece6`, and the held row's chain holds the spec's
fragments of the key in some order. -/
theorem queue6_finish_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (room : IpSpec.Available (conf s.config Q S F H) m1
      (IpSpec.key6 (octets (bytes packet)) fp.val))
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (compatible : ∃ code, IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group).fragments code)
    (n : Nat) (z : IpSpec.Zero)
    (done : IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1 (octets (bytes packet))
      at_.limit.val fp.val field.val at_.group) n z) :
    ∃ (found : Usize) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (nn : U32)
      (ecn : U8) (zr : engine.Zero B),
      reassembly6.Ip.queue6 inst s packet at_ fp field released =
        reassembly6.Ip.finish6 inst s found piece zero nn ecn released ∧
      nn.val = n ∧ n ≤ 65535 ∧
      RowKey s found (IpSpec.key6 (octets (bytes packet)) fp.val) ∧
      found ∉ releasedRows released ∧
      IpRust.zero bytes zr = z ∧ HeldIn bytes zr.header ∧
      (40 ≤ z.header.length ∧ z.header.length ≤ 40 + 65535) ∧
      (zero = some zr ∨ (zero = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
        r.zero = some zr)) ∧
      IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1 (octets (bytes packet))
        at_.limit.val fp.val field.val at_.group).fragments ecn.val ∧
      IpSpec.LastEcn (accumulated6 (conf s.config Q S F H) m1 (octets (bytes packet))
        at_.limit.val fp.val field.val at_.group).fragments ecn.val ∧
      fragment bytes piece = IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val ∧
      FragmentIn bytes piece ∧
      (z.nextHeaderField < z.header.length ∧ 6 ≤ z.nextHeaderField) ∧
      ∃ (r : engine.Reassembly B) (fs : List (engine.Fragment B)) (r0 : IpSpec.Reassembly),
        types.Links.get s.slots found = ok (some r) ∧ ChainHolds s.fragments r.fragments fs ∧
        (∀ f ∈ fs, FragmentIn bytes f) ∧
        (fs.map (fragment bytes)).Perm
          (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val)) ∧
        (∀ row ∈ rowsOf s.fragments r.fragments, row < F.val) ∧
        m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r0 ∧
        (IpSpec.key6 (octets (bytes packet)) fp.val, r0) ∈ m.slots := by
  set p := octets (bytes packet) with hp
  set cfg := conf s.config Q S F H with hcfg
  set acc := accumulated6 cfg m1 p at_.limit.val fp.val field.val at_.group with hacc
  obtain ⟨room', inside, small, f40⟩ := call.sizes
  have accF := accumulated6_fragments cfg m1 p at_.limit.val fp.val field.val at_.group
  have unmixed : ¬ (0 ∈ (heldFrags6 m1 (IpSpec.key6 p fp.val) ++
        [IpSpec.piece6 p at_.limit.val fp.val]).map IpSpec.Fragment.ecn ∧
      3 ∈ (heldFrags6 m1 (IpSpec.key6 p fp.val) ++
        [IpSpec.piece6 p at_.limit.val fp.val]).map IpSpec.Fragment.ecn) := by
    obtain ⟨code, okc⟩ := compatible
    rw [hacc, accF] at okc
    exact not_mixed okc
  obtain ⟨sl, a, b, i, found, hd, fs, start, eight, finish, word, i13, sc, t, nh, hv, htv, nhv,
    eightv, hk, hfound, hhold, hscan, startV, finishV, moreV, codeV, holdF, perm, lastV, zeroV,
    foundV, reachV, ceV, eq⟩ := queue6_rest bytes laws call kept room clean unmixed
  obtain ⟨lastN, ⟨n', lastN', cover⟩, zeroZ⟩ := done
  rw [lastN] at lastN'
  cases lastN'
  -- The end `n` is small: every fragment ends by octet 65535.
  have sub : ∀ e ∈ m1.slots, e ∈ m.slots := by
    obtain ⟨ks, -, m1eq, -⟩ := Released6.keys bytes call.rel call.released
    intro e he
    rw [m1eq, fold_put_none] at he
    exact (List.mem_filter.mp he).1
  have pieceSmall : (IpSpec.piece6 p at_.limit.val fp.val).finish ≤ 65535 := by
    have := queueable.2.1
    split at this <;> omega
  have nSmall : n ≤ 65535 := by
    refine complete_end_small cover ?_
    intro f hf
    rw [accF] at hf
    rcases List.mem_append.mp hf with hf | hf
    · cases look : m1.lookup (IpSpec.key6 p fp.val) with
      | none => simp [heldFrags6, look] at hf
      | some r =>
        obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
        simp only [heldFrags6, look, Option.map_some, Option.getD_some] at hf
        exact kept.fragmentEnd e (sub e he) f hf
    · rw [List.mem_singleton] at hf; subst hf; exact pieceSmall
  -- The end the engine passes is the spec's.
  set L : Option U32 := if decide (word &&& 1#u16 = 1#u16) then hd.last else some finish with hL
  have lastAcc : L.map (·.val) = acc.last := by
    rw [hacc, accumulated6_last]
    unfold IpSpec.FinalEnd
    rw [← moreV]
    cases mf : decide (word &&& 1#u16 = 1#u16)
    · simp only [hL, mf, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      rw [finishV]
    · simp only [hL, mf, ↓reduceIte]
      exact lastV
  obtain ⟨nn, hnn, nnv⟩ : ∃ nn : U32, L = some nn ∧ nn.val = n := by
    cases hl : L with
    | none => rw [hl] at lastAcc; rw [lastN] at lastAcc; cases lastAcc
    | some nn =>
      rw [hl, lastN] at lastAcc
      simp only [Option.map_some, Option.some.injEq] at lastAcc
      exact ⟨nn, rfl, lastAcc⟩
  have reached : nn.val ≤ sc.reach.val := by
    rw [reachV, nnv]
    intro pos hpos
    obtain ⟨f, hf, cv⟩ := cover pos hpos
    rw [hacc, accF] at hf
    exact ⟨f, hf, cv⟩
  -- The offset-zero record.
  have accZ := accumulated6_zero cfg m1 p at_.limit.val fp.val field.val at_.group
  rw [← hacc, zeroZ] at accZ
  have zIf : IpSpec.zeroIf6 cfg p at_.limit.val fp.val field.val at_.group
      (IpSpec.piece6 p at_.limit.val fp.val) =
      if start = 0#u32 then some (IpSpec.zero6of cfg p at_.limit.val fp.val field.val at_.group)
      else none := by
    unfold IpSpec.zeroIf6
    by_cases z0 : start = 0#u32
    · have : (IpSpec.piece6 p at_.limit.val fp.val).start = 0 := by rw [← startV, z0]; rfl
      simp [this, z0]
    · have : (IpSpec.piece6 p at_.limit.val fp.val).start ≠ 0 := fun h =>
        z0 (UScalar.eq_of_val_eq (by rw [startV, h]; rfl))
      simp [this, z0]
  have hasZ : (decide (start = 0#u32) || hd.has_zero) = true := by
    by_cases z0 : start = 0#u32
    · simp [z0]
    · rw [zIf] at accZ
      simp only [z0, ↓reduceIte] at accZ
      rw [zeroV, ← accZ]
      simp
  -- The packet is not new: a new one of one fragment would be whole.
  have look : ∃ r, m1.lookup (IpSpec.key6 p fp.val) = some r := by
    cases look : m1.lookup (IpSpec.key6 p fp.val) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      exfalso
      have hd0 : hd.last = none := by
        have := lastV
        rw [look] at this
        cases h : hd.last with
        | none => rfl
        | some x => rw [h] at this; cases this
      have z0 : start = 0#u32 := by
        by_contra z0
        rw [zIf] at accZ
        simp only [z0, ↓reduceIte, look, Option.bind_none] at accZ
        cases accZ
      have mf : decide (word &&& 1#u16 = 1#u16) = false := by
        cases mf : decide (word &&& 1#u16 = 1#u16)
        · rfl
        · have : L = none := by simp only [hL, mf, ↓reduceIte, hd0]
          rw [this] at hnn; cases hnn
      apply queueable.2.2.2
      refine ⟨?_, by rw [← piece6_more, ← moreV, mf]⟩
      have : (IpSpec.piece6 p at_.limit.val fp.val).start = 0 := by rw [← startV, z0]; rfl
      simp only [IpSpec.piece6] at this
      omega
  obtain ⟨r0, look0⟩ := look
  -- The row is held, with the fragment's key, and not released.
  obtain ⟨row', hrow', where_⟩ :=
    live_slot_spec bytes inst s m m1 call.rel released call.released (.V6 a b i)
  rw [hfound] at hrow'
  have e0 : row' = found := by simp only [ok.injEq] at hrow'; exact hrow'.symm
  subst row'
  rw [hk] at where_
  obtain ⟨okS, -, -, -, -, -⟩ := call.rel.slots
  rcases where_ with ⟨-, none_⟩ |
    ⟨rowS, notRel, r', e, item, hkey, look1, fs', holdF', arr, inF', rin, mem⟩
  · rw [look0] at none_; cases none_
  have rowMem : found.val ∈ rowsOf s.slots s.slot_chain := by
    have := (okS.held found.val rowS).mp ⟨r', item⟩
    simpa using this
  have rk : RowKey s found (IpSpec.key6 p fp.val) := ⟨rowMem, r', item, by rw [hkey, hk]⟩
  have er : e = r0 := by rw [look0] at look1; exact (Option.some.inj look1).symm
  -- The held chain: its fragments are the spec's, in some order, on rows below `F`.
  have chainFacts : (fs'.map (fragment bytes)).Perm (heldFrags6 m1 (IpSpec.key6 p fp.val)) ∧
      ∀ row ∈ rowsOf s.fragments r'.fragments, row < F.val := by
    obtain ⟨-, gs, gsPerm, -, -, ej⟩ := arr
    have ef : e.fragments = gs.map (fragment bytes) := by
      have := congrArg (fun x => x.2.fragments) ej
      simpa [slot] using this
    refine ⟨?_, ?_⟩
    · have hf : heldFrags6 m1 (IpSpec.key6 p fp.val) = e.fragments := by
        simp only [heldFrags6, look0, er, Option.map_some, Option.getD_some]
      rw [hf, ef]
      exact (gsPerm.map (fragment bytes)).symm
    · obtain ⟨-, xs, holdS, okF, -, -⟩ := call.rel.slots
      have lenR : (rowsOf s.slots s.slot_chain).length = xs.length := by
        rw [rowsOf, chainRows_length, holdS.length]
      obtain ⟨k, hkR, hkv⟩ := List.getElem_of_mem rowMem
      obtain ⟨rr, hrr, itemK⟩ := holdS.items k (by rw [← lenR]; exact hkR)
      rw [List.getElem?_eq_getElem hkR, hkv] at hrr
      cases hrr
      rw [item] at itemK
      have rx : r' = xs[k]'(by rw [← lenR]; exact hkR) := by simpa using itemK
      have memX : r' ∈ xs := by rw [rx]; exact List.getElem_mem _
      intro row hr
      have := okF.below row (List.mem_flatMap.mpr ⟨r'.fragments,
        List.mem_map.mpr ⟨r', memX, rfl⟩, hr⟩)
      have := okF.fresh
      omega
  -- The record `zr` and where it comes from.
  obtain ⟨zr, hzr, zin, z40, which, zfield⟩ : ∃ zr : engine.Zero B, IpRust.zero bytes zr = z ∧
      HeldIn bytes zr.header ∧ (40 ≤ z.header.length ∧ z.header.length ≤ 40 + 65535) ∧
      ((if start = 0#u32 then
          some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
            (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group)
        else none) = some zr ∨
        ((if start = 0#u32 then
          some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
            (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group)
        else none) = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
          r.zero = some zr)) ∧
      (z.nextHeaderField < z.header.length ∧ 6 ≤ z.nextHeaderField) := by
    by_cases z0 : start = 0#u32
    · rw [zIf] at accZ
      simp only [z0, ↓reduceIte, Option.some.injEq] at accZ
      refine ⟨newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
        (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group, ?_, ?_, ?_,
        .inl (by simp [z0]), ?_⟩
      · rw [newZero6_view bytes s packet t htv fp at_.limit field nh at_.group nhv
          (by have := call.walked.bounds call.walk.before; omega) (by omega), accZ]
      · refine ⟨by simp [newZero6], ?_⟩
        simp only [newZero6, htv]
        omega
      · have first : (IpSpec.piece6 p at_.limit.val fp.val).start = 0 := by
          rw [← startV, z0]; rfl
        have small6 := IpSpec.queueable_zero_small queueable first
        rw [accZ]
        simp only [IpSpec.zero6of, List.length_set, List.length_take]
        rw [hp, octets_length]
        constructor <;> omega
      · have bnds := call.walked.bounds call.walk.before
        have sixF : 6 ≤ field.val :=
          IpSpec.Reassembly6.walk_fragment_six cfg p at_.limit.val _ _ _ _ _ _ call.walk.six
            (by have := call.walk.header; omega) call.walked
        rw [accZ]
        simp only [IpSpec.zero6of, List.length_set, List.length_take]
        rw [hp, octets_length]
        constructor <;> omega
    · rw [zIf] at accZ
      obtain rfl : e = r0 := by rw [look0] at look1; exact (Option.some.inj look1).symm
      simp only [z0, ↓reduceIte, look0, Option.bind_some] at accZ
      obtain ⟨-, gs, -, -, -, ej⟩ := arr
      have ez : e.zero = r'.zero.map (IpRust.zero bytes) := by
        have := congrArg (fun x => x.2.zero) ej
        simpa [slot] using this
      rw [← accZ] at ez
      cases rz : r'.zero with
      | none => rw [rz] at ez; cases ez
      | some zr =>
        rw [rz] at ez
        simp only [Option.map_some, Option.some.injEq] at ez
        refine ⟨zr, ez.symm, (rin zr rz).1, ?_, .inr ⟨by simp [z0], r',
          links_get_some s.slots found rowS r' item, rz⟩,
          (kept.zeroStored _ mem z accZ.symm).2.1, kept.field6 _ mem z accZ.symm _ _ _ rfl⟩
        have low := (kept.zeroStored _ mem z accZ.symm).1
        exact ⟨by simpa [IpSpec.key6, IpSpec.headerOf] using low,
          kept.zero6 _ mem z accZ.symm _ _ _ rfl⟩
  refine ⟨found, newPiece6 packet eight at_.limit start (decide (word &&& 1#u16 = 1#u16))
      (i13 &&& 3#u8) (UScalar.cast .U32 hd.chain.len),
    (if start = 0#u32 then
      some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
        (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group)
    else none), nn, if sc.seen &&& 8#u8 != 0#u8 then 3#u8 else (i13 &&& 3#u8), zr, ?_, nnv,
    nSmall, rk, notRel, hzr, zin, z40, which, ?_, ?_, ?_, ?_, zfield, r', fs', r0,
    links_get_some s.slots found rowS r' item, holdF', inF', chainFacts.1, chainFacts.2, look0,
    by rw [← er]; exact mem⟩
  · rw [eq]
    simp only [hnn]
    simp only [queue6Rest, reached, hasZ, and_self, ↓reduceIte]
    by_cases h8 : (sc.seen &&& 8#u8 != 0#u8) = true <;> simp [h8] <;> rfl
  -- RFC 3168 5.3: CE when a fragment has it, else the completing fragment's.
  · obtain ⟨code0, ok0⟩ := compatible
    have codes : (acc.fragments.map IpSpec.Fragment.ecn) =
        (heldFrags6 m1 (IpSpec.key6 p fp.val) ++
          [IpSpec.piece6 p at_.limit.val fp.val]).map IpSpec.Fragment.ecn := by
      rw [hacc, accF]
    have c4 : (i13 &&& 3#u8).val < 4 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have pieceCode : (i13 &&& 3#u8).val = (IpSpec.piece6 p at_.limit.val fp.val).ecn := by
      rw [← codeV, Nat.mod_eq_of_lt c4]
    by_cases ce : (sc.seen &&& 8#u8) ≠ 0#u8
    · have three : 3 ∈ acc.fragments.map IpSpec.Fragment.ecn := by rw [codes]; exact ceV.mp ce
      have pick : (if sc.seen &&& 8#u8 != 0#u8 then 3#u8 else (i13 &&& 3#u8)).val = 3 := by
        simp [bne_iff_ne.mpr ce]
      rw [pick]
      have e3 : code0 = 3 := (ok0.2.1 three).2
      rw [← e3]
      exact ok0
    · have no3 : 3 ∉ acc.fragments.map IpSpec.Fragment.ecn := fun h =>
        ce (ceV.mpr (by rw [← codes]; exact h))
      have pick : (if sc.seen &&& 8#u8 != 0#u8 then 3#u8 else (i13 &&& 3#u8)).val =
          (IpSpec.piece6 p at_.limit.val fp.val).ecn := by
        simp only [Classical.not_not.mp ce, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact pieceCode
      rw [pick]
      refine ⟨by rw [← pieceCode]; exact c4, fun h => absurd h no3, ?_⟩
      intro c _ same
      exact same _ (by rw [codes]; simp)
  · have codes : (acc.fragments.map IpSpec.Fragment.ecn) =
        (heldFrags6 m1 (IpSpec.key6 p fp.val) ++
          [IpSpec.piece6 p at_.limit.val fp.val]).map IpSpec.Fragment.ecn := by
      rw [hacc, accF]
    have c4 : (i13 &&& 3#u8).val < 4 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have pieceCode : (i13 &&& 3#u8).val = (IpSpec.piece6 p at_.limit.val fp.val).ecn := by
      rw [← codeV, Nat.mod_eq_of_lt c4]
    intro no3 f last _
    have ce : ¬ (sc.seen &&& 8#u8) ≠ 0#u8 := fun h =>
      no3 (by rw [codes]; exact ceV.mp h)
    have lastP : f = IpSpec.piece6 p at_.limit.val fp.val := by
      rw [hacc, accF, List.getLast?_append, List.getLast?_singleton] at last
      simpa using last.symm
    simp only [Classical.not_not.mp ce, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [lastP, pieceCode]
  · have c4 : (i13 &&& 3#u8).val < 4 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [moreV]
    exact newPiece6_view bytes packet eight at_.limit fp.val start (i13 &&& 3#u8) _ eightv startV
      codeV c4
  · show HeldIn bytes { buf := packet, span := { start := eight, «end» := at_.limit } }
    have bnds := call.walked.bounds call.walk.before
    refine ⟨?_, ?_⟩ <;> simp only <;> omega

/-- `first6` hands back a copy of the header of the offset-zero record
`zr`: the new one, or the one the reassembly in row `found` holds. -/
theorem first6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (found : Usize) (zero : Option (engine.Zero B))
    (zr : engine.Zero B)
    (which : zero = some zr ∨ (zero = none ∧ ∃ r, types.Links.get s.slots found = ok (some r) ∧
      r.zero = some zr)) :
    ∃ first, reassembly6.Ip.first6 inst s found zero = ok (some first) ∧
      held bytes first.header = held bytes zr.header ∧
      (HeldIn bytes zr.header → HeldIn bytes first.header) ∧
      first.field.val = zr.next_header_field.val ∧ first.next = zr.next_header ∧
      first.group = zr.link_group := by
  obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws zr.header
  have fv : (UScalar.cast .Usize zr.next_header_field).val = zr.next_header_field.val :=
    U32.cast_Usize_val_eq _
  refine ⟨⟨h, UScalar.cast .Usize zr.next_header_field, zr.next_header, zr.link_group⟩, ?_,
    hhv, hhin, fv, rfl, rfl⟩
  rcases which with rfl | ⟨rfl, r, get, hz⟩
  · simp [reassembly6.Ip.first6, reassembly6.first6_of, hh, lift]
  · simp [reassembly6.Ip.first6, reassembly6.first6_of, get, hz, hh, lift]

/-- RFC 8200 4.5 (`Receive6.finishTooLong`): a fragment that completes its
packet, whose offset-zero headers push the Payload Length past 65,535
octets or the packet past EMTU_R, gives the reassembly up; the walk ends
with the released rows and the reassembly freed. The offset-zero headers
are at most 65,575 octets (`Kept.zero6`, or `Queueable` for a new first
fragment). -/
theorem fragment6_finishTooLong {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (room : IpSpec.Available (conf s.config Q S F H) m1
      (IpSpec.key6 (octets (bytes packet)) fp.val))
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (compatible : ∃ code, IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group).fragments code)
    (n : Nat) (z : IpSpec.Zero)
    (done : IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1 (octets (bytes packet))
      at_.limit.val fp.val field.val at_.group) n z)
    (long : 65535 < z.header.length - 40 + n ∨ (conf s.config Q S F H).emtu6 < z.header.length + n) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨found, piece, zero, nn, ecn, zr, eq, nnv, nSmall, rk, notRel, hzr, zin, z40, which,
    -, -⟩ :=
    queue6_finish_front bytes laws call kept queueable room clean compatible n z done
  obtain ⟨first, hfirst, hfh, hfin, -, -, -⟩ := first6_spec bytes laws s found zero zr which
  obtain ⟨head, hhead, headv⟩ := held_bytes bytes laws first.header (hfin zin)
  have hlv : head.val.length = z.header.length := by
    rw [← octets_length, headv, hfh, ← hzr]
    simp [IpRust.zero]
  obtain ⟨s1, s2, hs1, hs2, rel2, fd⟩ :=
    free_released_then_slot bytes inst s m m1 call.rel released call.released found _ rk notRel
  have umax : 4294967295 ≤ Usize.max := by scalar_tac
  have cn : (UScalar.cast .Usize nn).val = nn.val := U32.cast_Usize_val_eq nn
  have hlen : (Slice.len head).val = z.header.length := by rw [← hlv]; simp [Slice.len]
  have long0 := long
  have headerSmall : z.header.length ≤ 40 + 65535 := z40.2
  simp only [conf] at long
  obtain ⟨outLen, hout, houtv⟩ := ok_of_spec
    (Usize.add_spec (x := Slice.len head) (y := UScalar.cast .Usize nn)
      (by rw [hlen, cn, nnv]; omega))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (Usize.sub_spec (x := Slice.len head) (y := 40#usize) (by rw [hlen]; simp; omega))
  have i1v : i1.val = z.header.length - 40 := by rw [hi1v.1, hlen]; simp
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
    (Usize.add_spec (x := i1) (y := UScalar.cast .Usize nn) (by rw [i1v, cn, nnv]; omega))
  have outv : outLen.val = z.header.length + n := by rw [houtv, hlen, cn, nnv]
  have c64o : (UScalar.cast .U64 outLen).val = outLen.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    rw [outv]; simp; omega
  have big : ((i3 > 65535#usize) || (UScalar.cast .U64 outLen > UScalar.cast .U64 s.config.emtu6)) =
      true := by
    have i3v : i3.val = z.header.length - 40 + n := by rw [hi3v, i1v, cn, nnv]
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, i3v, c64o, outv,
      U32.cast_U64_val_eq]
    rcases long with l | l
    · left; simp; omega
    · right; omega
  refine ⟨s2, ?_, walk6_end bytes call.walk (.finishTooLong _ _ _ _ _ _ _ _ _ fp.val field.val n z
    call.walked queueable fits room (fun r h => ⟨(clean r h).1, fun old ho => ((clean r h).2.1 old ho).1,
      (clean r h).2.2⟩) done long0) rel2 fd⟩
  rw [fragment6_queues bytes laws call queueable fits, eq]
  unfold reassembly6.Ip.finish6
  simp only [hfirst, bind_ok, hhead, lift, hout, hi1, hi3, big, ↓reduceIte, hs1, hs2]

end Finish6

end IpRust

#print axioms IpRust.queue6_finish_front
#print axioms IpRust.first6_spec
#print axioms IpRust.fragment6_finishTooLong
