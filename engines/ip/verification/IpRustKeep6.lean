import IpRustFinish6
import IpRustFragment6Problems

/-! # A fragment that joins its reassembly (RFC 8200 4.5, `Receive6.keep`)

* `walk_fragment_eq`: one walk reaches one Fragment header.
* `receive6_keep_inv`: at a queueable fragment that fits, with room, meeting
  no held fragment, agreeing with the known end, mixing no CE with
  Not-ECT and completing nothing, `keep` is the only result.
* `fragment6_keep_alone`: with no completed reassembly on the way, the
  engine keeps the fragment (`keep`), or, with no room, is left as it was
  while no result fits (`Admitted.congested`). Two premises are open
  items: `alone` (the released case is `keep6`'s second path) and
  `zeroFits` (I5's `keep_spec` bounds an offset-zero record by 131072
  octets, an IPv6 one can be 131142).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Keep6

variable {B : Type} (bytes : B → List U8)

theorem walk_fragment_eq {cfg : IpSpec.Config} {p : List UInt8}
    {limit nh position field : Nat} {first : Bool} {fp f fp' f' : Nat}
    (a : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (b : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp' f') :
    fp' = fp ∧ f' = f := by
  rw [a] at b
  cases b
  exact ⟨rfl, rfl⟩

/-- `Receive6.keep` is the only result at a Fragment header when the
fragment is queueable, fits EMTU_R, has room, meets no held fragment (no
overlap, no exact copy), agrees with the known end, mixes no CE with
Not-ECT and completes nothing. -/
theorem receive6_keep_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (queueable : IpSpec.Queueable cfg p limit fp) (fits : IpSpec.Fits6 cfg p limit fp)
    (room : IpSpec.Available cfg s (IpSpec.key6 p fp))
    (clean : ∀ r, s.lookup (IpSpec.key6 p fp) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ IpSpec.Overlap old (IpSpec.piece6 p limit fp) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 p limit fp)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments code)
    (incomplete : ∀ n z, ¬ IpSpec.Finished
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))) n z) :
    mid = s.put (IpSpec.key6 p fp) (some (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp))
      (IpSpec.piece6 p limit fp) (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp)))) := by
  obtain ⟨aligned, short, headers, notWhole⟩ := queueable
  cases h
  case upper w _ => rw [walked] at w; cases w
  case noNext w => rw [walked] at w; cases w
  case discard w => rw [walked] at w; rcases w with w | w <;> cases w
  case problem w => rw [walked] at w; cases w
  all_goals
    obtain ⟨rfl, rfl⟩ := walk_fragment_eq (b := walked)
      ‹IpSpec.walkFrom cfg p limit nh position field first = .fragment _ _›
  case unaligned => exact absurd aligned ‹¬ IpSpec.Aligned _›
  case tooLong => have := ‹65535 < _›; omega
  case headless =>
    have missing := ‹IpSpec.headersIncluded cfg p limit _ = false›
    rw [headers ‹IpSpec.fragOffset p _ = 0›] at missing; cases missing
  case atomic => exact absurd ‹IpSpec.fragOffset p _ = 0 ∧ IpSpec.fragMore p _ = false› notWhole
  case oversizeDrop => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case oversizeRemove => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case full =>
    have occupied := ‹cfg.slots ≤ s.slots.length›
    rcases room with present | free
    · exact absurd ‹s.lookup _ = none› present
    · omega
  case abandoned =>
    obtain ⟨r, found, gone⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧ r.abandoned = true :=
      ⟨_, ‹_›, ‹_›⟩
    rw [(clean r found).1] at gone; cases gone
  case overlap =>
    obtain ⟨r, found, old, ho, o⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.Overlap old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd o ((clean r found).2.1 old ho).1
  case duplicate =>
    obtain ⟨r, found, old, ho, sm⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.SameFragment old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd sm ((clean r found).2.1 old ho).2
  case inconsistentDrop =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case inconsistentRemove =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case keep => rfl
  case ecnConflict =>
    obtain ⟨code, okc⟩ := compatible
    exact absurd okc (‹∀ code, ¬ IpSpec.ReassemblyEcn _ code› code)
  case finish => exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)
  case finishTooLong => exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)


/-- RFC 8200 4.5 (`Receive6.keep`): a fragment that passes the checks, meets
no held fragment, agrees with the known end, mixes no CE with Not-ECT and
completes nothing joins its reassembly; when the engine has no fragment
row, no reassembly row or not the storage, it is left as it was while no
result fits (`Admitted.congested`). Open premises: `alone` (no completed
reassembly on the way; the other case is `keep6`'s second path) and
`zeroFits` (`keep_spec` bounds an offset-zero record by 131072 octets). -/
theorem fragment6_keep_alone {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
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
    (incomplete : ∀ n z, ¬ IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group) n z)
    (alone : released.count.val = 0)
    (zeroFits : fp.val + at_.limit.val ≤ 131072) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room', inside, small, f40⟩ := call.sizes
  have rel := call.rel
  have m1m : m1 = m := by
    obtain ⟨-, -, ks, rows, m1eq⟩ := call.released
    have e : releasedRows released = [] := by simp [releasedRows, alone]
    rw [e] at rows
    cases rows
    exact m1eq
  have accF := accumulated6_fragments (conf s.config Q S F H) m1 (octets (bytes packet))
    at_.limit.val fp.val field.val at_.group
  have unmixed : ¬ (0 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
        [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn ∧
      3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
        [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn) := by
    obtain ⟨code, okc⟩ := compatible
    rw [accF] at okc
    exact not_mixed okc
  obtain ⟨sl, a, b, i, found, hd, fs, start, eight, finish, word, i13, sc, t, nh, hv, htv, nhv,
    eightv, hk, hfound, hhold, hscan, startV, finishV, moreV, codeV, holdF, perm, lastV, zeroV,
    foundV, reachV, eq⟩ := queue6_rest bytes laws call kept room clean unmixed
  subst m1m
  set p := octets (bytes packet) with hp
  set cfg := conf s.config Q S F H with hcfg
  set acc := accumulated6 cfg m1 p at_.limit.val fp.val field.val at_.group with hacc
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
  have bnds := call.walked.bounds call.walk.before
  set zero : Option (engine.Zero B) := if start = 0#u32 then
      some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
        (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group)
    else none with hzero
  have zeroMap : zero.map (IpRust.zero bytes) = IpSpec.zeroIf6 cfg p at_.limit.val fp.val
      field.val at_.group (IpSpec.piece6 p at_.limit.val fp.val) := by
    rw [zIf, hzero]
    by_cases z0 : start = 0#u32
    · simp only [z0, ↓reduceIte, Option.map_some]
      rw [newZero6_view bytes s packet t htv fp at_.limit field nh at_.group nhv
        (by omega) (by omega)]
    · simp [z0]
  -- The engine keeps the fragment: it completes nothing.
  have notDone : ∀ nn : U32, L = some nn →
      ¬ (nn.val ≤ sc.reach.val ∧ (decide (start = 0#u32) || hd.has_zero) = true) := by
    rintro nn hn ⟨reached, hasZ⟩
    have lastN : acc.last = some nn.val := by rw [← lastAcc, hn]; rfl
    have zeroSome : ∃ z, acc.zero = some z := by
      rw [hacc, accumulated6_zero, zIf]
      by_cases z0 : start = 0#u32
      · simp [z0]
      · simp only [z0, ↓reduceIte]
        simp only [z0, decide_false, Bool.false_or] at hasZ
        rw [zeroV] at hasZ
        exact Option.isSome_iff_exists.mp hasZ
    obtain ⟨z, hz⟩ := zeroSome
    refine incomplete nn.val z ⟨lastN, ⟨nn.val, lastN, ?_⟩, hz⟩
    rw [hacc, accF]
    exact (reachV nn.val).mp reached
  have count0 : released.count = 0#usize := UScalar.eq_of_val_eq (by simpa using alone)
  set piece := newPiece6 packet eight at_.limit start (decide (word &&& 1#u16 = 1#u16))
    (i13 &&& 3#u8) (UScalar.cast .U32 hd.chain.len) with hpiece
  have toKeep : queue6Rest inst s found (.V6 a b i) piece zero L
      (decide (start = 0#u32) || hd.has_zero) sc released =
      (do
        let s1 ← reassembly6.Ip.keep6 inst s found (.V6 a b i) piece zero L sc.after released
        ok (receive6.Next6.Done, s1)) := by
    cases hl : L with
    | none => rfl
    | some nn =>
      simp only [queue6Rest]
      rw [ite_eq_right (notDone nn hl)]
  -- `keep`'s premises.
  have keyV : key (.V6 a b i) = IpSpec.key6 p fp.val := hk
  have code4 : (i13 &&& 3#u8).val < 4 := by
    rw [UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have pieceV : fragment bytes piece = IpSpec.piece6 p at_.limit.val fp.val := by
    rw [hpiece, moreV]
    exact newPiece6_view bytes packet eight at_.limit fp.val start (i13 &&& 3#u8) _ eightv startV
      codeV code4
  have keptV : IpRust.kept bytes m1 (.V6 a b i) piece zero =
      m1.put (IpSpec.key6 p fp.val) (some acc) := by
    unfold IpRust.kept
    rw [keyV, pieceV, zeroMap]
    rfl
  obtain ⟨okS, xs, holdS, -, inSlots, -⟩ := rel.slots
  have heldLen : (heldFrags6 m1 (IpSpec.key6 p fp.val)).length = fs.length := by
    rw [← perm.length_eq, List.length_map]
  have chainLt : hd.chain.len.val < 2 ^ 32 := by
    rw [holdF.length, ← heldLen]
    have fr := rel.fits.2.2.2.2.2.1
    rw [← hcfg] at fr
    have sz := rel.sizes.2.2
    have le : (heldFrags6 m1 (IpSpec.key6 p fp.val)).length ≤
        (m1.slots.map (fun e => e.2.fragments.length)).sum := by
      cases look : m1.lookup (IpSpec.key6 p fp.val) with
      | none => simp [heldFrags6, look]
      | some r =>
        obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
        simp only [heldFrags6, look, Option.map_some, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map_of_mem he)
    simp only [endRow] at sz
    have : cfg.fragmentRows = F.val := rfl
    omega
  have arrivalV : piece.arrival.val = (((m1.lookup (key (.V6 a b i))).map
      (·.fragments)).getD []).length := by
    rw [keyV]
    show (UScalar.cast .U32 hd.chain.len).val = (heldFrags6 m1 (IpSpec.key6 p fp.val)).length
    rw [UScalar.cast_val_eq, heldLen, ← holdF.length]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt chainLt
  have lastK : L.map (·.val) = IpSpec.FinalEnd ((m1.lookup (key (.V6 a b i))).bind (·.last))
      (fragment bytes piece) := by
    rw [lastAcc, keyV, pieceV, hacc, accumulated6_last]
  -- Where the row is.
  obtain ⟨row', hrow', where_⟩ :=
    live_slot_spec bytes inst s m1 m1 rel released call.released (.V6 a b i)
  rw [hfound] at hrow'
  have e0 : row' = found := by simp only [ok.injEq] at hrow'; exact hrow'.symm
  subst row'
  have atK : (S.val ≤ found.val ∧ m1.lookup (key (.V6 a b i)) = none) ∨
      ∃ q : Nat, (rowsOf s.slots s.slot_chain)[q]? = some found.val ∧
        (m1.slots[q]?).map Prod.fst = some (key (.V6 a b i)) := by
    rcases where_ with ⟨big, none_⟩ | ⟨rowS, -, r', e, item, hkey, -, -⟩
    · exact .inl ⟨big, none_⟩
    · have rowMem : found.val ∈ rowsOf s.slots s.slot_chain := by
        have := (okS.held found.val rowS).mp ⟨r', item⟩
        simpa using this
      obtain ⟨q, hq, hrow, hkq⟩ := rowKey_pos bytes rel (k := key (.V6 a b i))
        ⟨rowMem, r', item, by rw [hkey]⟩
      refine .inr ⟨q, hrow, ?_⟩
      rw [List.getElem?_eq_getElem hq]
      simp [hkq]
  -- The held fragments, inside their buffers, and what `scan` says of where
  -- the new one goes.
  obtain ⟨found', hd', fs', hfound', hhold', -, holdF', fin', sorted', ends', -, -, -, -, -, -⟩ :=
    queue6_held bytes inst s m1 m1 rel released call.released kept.ecn kept.fragmentEnd (.V6 a b i)
  rw [hfound] at hfound'
  simp only [ok.injEq] at hfound'
  subst hfound'
  rw [hhold] at hhold'
  simp only [ok.injEq] at hhold'
  subst hhold'
  obtain rfl := chainHolds_unique holdF holdF'
  obtain ⟨sc', hscan', -, -, -, -, afterZ, afterP⟩ := scan_spec bytes
    inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain fs holdF fin'
    (fun f hf => Nat.lt_of_le_of_lt (ends' f hf) (by decide))
    (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8)
  rw [hscan] at hscan'
  simp only [ok.injEq] at hscan'
  subst hscan'
  have c64 : (UScalar.cast .U64 start).val = start.val := by
    rw [UScalar.cast_val_eq]; have := start.hBounds; simp at this ⊢; omega
  rw [c64] at afterZ afterP
  have owned : ∀ r, found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
      r.fragments = hd.chain := by
    intro r lt item
    have get : types.Links.get s.slots found = ok (some r) := links_get_some s.slots found lt r item
    have h2 : reassembly.Ip.hold inst s found =
        ok (reassembly.Hold.mk r.fragments r.last r.zero.isSome) := by
      simp [reassembly.Ip.hold, get, reassembly.hold_of, core.option.Option.is_some]
    rw [hhold] at h2
    simp only [ok.injEq] at h2
    rw [h2]
  have placeK : ∀ r fs', found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
      ChainHolds s.fragments r.fragments fs' →
      ((fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length = 0 ∧
          F.val ≤ sc.after.val) ∨
        (0 < (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ∧
          (rowsOf s.fragments r.fragments)[
            (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length - 1]? =
            some sc.after.val) := by
    intro r fs'' lt item hold'
    have same := owned r lt item
    rw [same] at hold' ⊢
    obtain rfl := chainHolds_unique holdF hold'
    show ((before start.val fs).length = 0 ∧ F.val ≤ sc.after.val) ∨
      (0 < (before start.val fs).length ∧
        (rowsOf s.fragments hd.chain)[(before start.val fs).length - 1]? = some sc.after.val)
    by_cases z : (before start.val fs).length = 0
    · refine .inl ⟨z, ?_⟩
      rw [afterZ z, end_val]
      exact rel.sizes.2.2
    · exact .inr ⟨Nat.pos_of_ne_zero z, afterP (Nat.pos_of_ne_zero z)⟩
  have pieceIn : FragmentIn bytes piece := by
    show HeldIn bytes { buf := packet, span := { start := eight, «end» := at_.limit } }
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  have pieceSmall : (held bytes piece.data).length ≤ 65535 := by
    show (held bytes { buf := packet, span := { start := eight, «end» := at_.limit } }).length ≤ 65535
    rw [held_range]
    simp only [List.length_take, List.length_drop]
    omega
  have zeroIn : ∀ zr, zero = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking := by
    intro zr hz
    by_cases z0 : start = 0#u32
    · simp only [hzero, z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      refine ⟨⟨by simp [newZero6], ?_⟩, ⟨by simp [newZero6], ?_⟩⟩ <;>
        simp only [newZero6, htv] <;> omega
    · simp [hzero, z0] at hz
  have zeroSize : ∀ zr, zero = some zr →
      0 < (held bytes zr.header).length + (held bytes zr.invoking).length ∧
      (held bytes zr.header).length + (held bytes zr.invoking).length ≤ 131072 := by
    intro zr hz
    by_cases z0 : start = 0#u32
    · simp only [hzero, z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      simp only [newZero6, held_range, htv, List.length_take, List.length_drop, octets_length,
        show (0#usize).val = 0 from rfl, Nat.sub_zero]
      constructor <;> omega
    · simp [hzero, z0] at hz
  -- The spec's step to the kept state.
  have here : ReceiveAt cfg m1 p at_ (m1.put (IpSpec.key6 p fp.val) (some acc)) :=
    .keep _ _ _ _ _ _ _ _ _ fp.val field.val call.walked queueable fits room
      (fun r h => ⟨(clean r h).1, fun old ho => ((clean r h).2.1 old ho).1, (clean r h).2.2⟩)
      incomplete
  have ctrl : (m1.put (IpSpec.key6 p fp.val) (some acc)).controls = [] := rel.controls
  have errs : (m1.put (IpSpec.key6 p fp.val) (some acc)).errors = [] := rel.errors
  have tr : IpSpec.Transition cfg m1 (.packet6 p0 lm) (m1.put (IpSpec.key6 p fp.val) (some acc)) :=
    .packet6 m1 _ _ p0 lm call.walk.wf call.walk.addressed (call.walk.into _ here)
      (.done _ ctrl errs)
  have fresh' : IpSpec.Fresh cfg (IpRust.kept bytes m1 (.V6 a b i) piece zero) := by
    rw [keptV]; exact IpSpec.transition_fresh rel.valid tr rel.freshSlots
  have headers' : ∀ e ∈ (IpRust.kept bytes m1 (.V6 a b i) piece zero).slots,
      IpSpec.ZeroHasHeader e := by
    rw [keptV]
    refine IpSpec.put_zeroHeaders m1 _ _ rel.zeroHeaders ?_
    rintro r ⟨⟩ z hz
    simp only at hz
    rw [hacc, accumulated6_zero, zIf] at hz
    by_cases z0 : start = 0#u32
    · simp only [z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      simp only [IpSpec.key6, IpSpec.headerOf, IpSpec.zero6of, List.length_take]
      rw [hp, octets_length]
      omega
    · simp only [z0, ↓reduceIte] at hz
      cases look : m1.lookup (IpSpec.key6 p fp.val) with
      | none => rw [look] at hz; cases hz
      | some r0 =>
        rw [look] at hz
        obtain ⟨e, he, ek, er⟩ := IpSpec.lookup_mem look
        have := rel.zeroHeaders e he z (by rw [er]; exact hz)
        rw [ek] at this
        exact this
  obtain ⟨s', hkeep, cfg', handles, out⟩ := keep_spec bytes inst s m1 rel found (.V6 a b i)
    piece zero L sc.after (by rw [keyV]; exact room) atK pieceIn pieceSmall zeroIn zeroSize
    arrivalV lastK placeK fresh' headers'
  rw [keptV] at out
  have run : reassembly6.Ip.fragment6 inst s packet at_ fp field released =
      ok (receive6.Next6.Done, s') := by
    rw [fragment6_queues bytes laws call queueable fits, eq, toKeep]
    unfold reassembly6.Ip.keep6
    simp [count0, hkeep]
  have drainDone : ∀ y, IpSpec.IcmpDrain cfg (m1.put (IpSpec.key6 p fp.val) (some acc)) y →
      y = m1.put (IpSpec.key6 p fp.val) (some acc) := by
    intro y d
    cases d with
    | done => rfl
    | control _ _ _ _ _ head => rw [ctrl] at head; cases head
    | error _ _ _ _ _ head => rw [errs] at head; cases head
  rcases out with rel' | ⟨rfl, full⟩
  · exact ⟨s', run, cfg', handles, _, .accept tr (by rw [← cfg']; exact rel'.fits), rel'⟩
  · refine ⟨_, run, walk6_reported bytes rel call.walk here
      (fun mid' h => receive6_keep_inv h call.walked queueable fits room clean compatible
        incomplete) rfl (HandlesStep.refl _) (.inr ⟨rfl, ⟨_, .done _ ctrl errs⟩, ?_⟩)⟩
    rintro ⟨after, d, fit⟩
    exact full (drainDone after d ▸ fit)
end Keep6

end IpRust

#print axioms IpRust.receive6_keep_inv
#print axioms IpRust.fragment6_keep_alone
