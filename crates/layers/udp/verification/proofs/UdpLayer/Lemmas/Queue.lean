import UdpLayer.Effect.SameFamily
import UdpLayer.Lemmas.QueueSend

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-! ## Checking the sources of queued sends

`Queue::check_sources` rewrites the source check of each queued send's entry
(`Entry::Outbound`'s `source`) and nothing else. -/

/-- The parts an `Entry::Outbound` carries: Source Port, source check, TOS,
TTL, DF flag and count of IP options. -/
structure _root_.UdpLayerSim.Outbound where
  srcPort : U16
  check : SourceCheck
  tos : U8
  ttl : Option U8
  df : fictionet_interface_datagrams.DfMode
  options : fictionet_interface_datagrams.Leading

/-- Whether an address can record the withdrawal of a named source. -/
def namedSource : fictionet_core.addresses.Address → Bool
  | .V4 a =>
      let address := core.num.U32.from_be_bytes a
      (address != 0#u32) && !(UdpEffect.isGroup4 address)
  | .V6 a =>
      let address := core.num.U128.from_be_bytes a
      (address != 0#u128) && !(UdpEffect.isGroup6 address)

/-- Remember the loss of a previously accepted named source. -/
def recheckOf (localAddress : fictionet_core.addresses.Address) :
    SourceCheck → SourceCheck → SourceCheck
  | .Held, .Unchecked | .Withdrawn, .Unchecked =>
      if namedSource localAddress then .Withdrawn else .Unchecked
  | _, checked => checked

private theorem read_recheck_named (localAddress : fictionet_core.addresses.Address)
    (source checked : SourceCheck) :
    (do
      let wasHeld ← match source with
        | .Unchecked => ok false
        | .Held => ok true
        | .Unspecified => ok false
        | .Revoked => ok false
        | .Withdrawn => ok true
      let named ← match localAddress with
        | .V4 a => do
          let address ← lift (core.num.U32.from_be_bytes a)
          let top ← address >>> 28#i32
          ok (((address != 0#u32) && (top != 14#u32)) && (address != core.num.U32.MAX))
        | .V6 a => do
          let address ← lift (core.num.U128.from_be_bytes a)
          let top ← address >>> 120#i32
          ok ((address != 0#u128) && (top != 255#u128))
      let missing ← match checked with
        | .Unchecked => ok true
        | .Held => ok false
        | .Unspecified => ok false
        | .Revoked => ok false
        | .Withdrawn => ok false
      if (missing && wasHeld) && named then ok .Withdrawn else ok checked) =
      ok (recheckOf localAddress source checked) := by
  cases localAddress with
  | V4 a =>
    obtain ⟨top, shifted, group⟩ := UdpEffect.group4_shift (core.num.U32.from_be_bytes a)
    cases source <;> cases checked <;>
      simp [lift, shifted, group, recheckOf, namedSource, and_assoc] <;> split <;> rfl
  | V6 a =>
    obtain ⟨top, shifted, group⟩ := UdpEffect.group6_shift (core.num.U128.from_be_bytes a)
    cases source <;> cases checked <;>
      simp [lift, shifted, group, recheckOf, namedSource] <;> split <;> rfl

theorem recheckOf_unchecked (localAddress : fictionet_core.addresses.Address)
    (previous : SourceCheck) :
    recheckOf localAddress previous .Unchecked = .Unchecked ∨
      recheckOf localAddress previous .Unchecked = .Withdrawn := by
  cases previous <;> simp [recheckOf]

theorem recheckOf_held (localAddress : fictionet_core.addresses.Address)
    (previous : SourceCheck) : recheckOf localAddress previous .Held = .Held := by
  cases previous <;> rfl

theorem recheckOf_not_unspecified (localAddress : fictionet_core.addresses.Address)
    (previous checked : SourceCheck) (h : checked ≠ .Unspecified) :
    recheckOf localAddress previous checked ≠ .Unspecified := by
  cases previous <;> cases checked <;> simp_all [recheckOf] <;> split <;> simp

theorem recheckOf_not_revoked (localAddress : fictionet_core.addresses.Address)
    (previous checked : SourceCheck) (h : checked ≠ .Revoked) :
    recheckOf localAddress previous checked ≠ .Revoked := by
  cases previous <;> cases checked <;> simp_all [recheckOf] <;> split <;> simp

/-- `m`'s entry is `Entry::Outbound` with the parts `o`, its source check
neither `SourceCheck::Unspecified` nor `SourceCheck::Revoked`, and the entry
`e` is it with the source check
`sc'`, the source check against `s4`, `s6` and the host's addresses `a`
(`checkOf`) when the source and remote are of one family. The written check
records withdrawal if the previous named source was accepted. -/
structure Rechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (m : Meta) (e : Entry)
    (o : UdpLayerSim.Outbound) (sc' : SourceCheck) : Prop where
  /-- `m`'s entry is outbound, with the parts `o`. -/
  outbound : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df o.options
  /-- Its source check is not `Unspecified`. -/
  specified : o.check ≠ .Unspecified
  /-- Its source check is not `Revoked`. -/
  not_revoked : o.check ≠ .Revoked
  /-- `e` is it with the source check `sc'`. -/
  rewritten : e = .Outbound o.srcPort sc' o.tos o.ttl o.df o.options
  /-- `sc'` is the source check when the source and remote are of one family. -/
  checked : same_family m.local m.remote = ok true →
    recheckOf m.local o.check (UdpEffect.checkOf s4 s6 a m.local) = sc'

/-- `m'` is `m` with at most its source check changed, to what `check`
answers against `s4`, `s6` and the host's addresses `a` when the source and
remote are of one family; an entry that names the unspecified address under
a bootstrap permission (`SourceCheck::Unspecified`, `SourceCheck::Revoked`)
keeps its mark. -/
structure SameBut (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (m m' : Meta) : Prop where
  /-- `m'` is `m` but for its entry. -/
  rest : m' = { m with entry := m'.entry }
  /-- Its entry is `m`'s, or `m`'s rechecked. -/
  entry : m'.entry = m.entry ∨ ∃ o sc', Rechecked s4 s6 a m m'.entry o sc'

theorem sameBut_refl (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (m : Meta) :
    SameBut s4 s6 a m m := { rest := rfl, entry := Or.inl rfl }

def QueueRechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (m m' : Meta) : Prop :=
  m' = { m with entry := m'.entry } ∧
  match m.entry with
  | .Outbound sp sc tos hl df opts =>
      match sc with
      | .Unspecified | .Revoked => m'.entry = m.entry
      | .Unchecked | .Held | .Withdrawn => ∃ sc', m'.entry = .Outbound sp sc' tos hl df opts ∧
        (same_family m.local m.remote = ok true → recheckOf m.local sc (UdpEffect.checkOf s4 s6 a m.local) = sc')
  | .Datagram _ _ _ => m'.entry = m.entry

theorem QueueRechecked.sameBut {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}
    {m m' : Meta} (h : QueueRechecked s4 s6 a m m') : SameBut s4 s6 a m m' := by
  unfold QueueRechecked at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases hEnt : m.entry with
  | Datagram _ _ _ => rw [hEnt] at h2; exact Or.inl h2
  | Outbound sp sc tos hl df opts =>
    rw [hEnt] at h2
    cases sc with
    | Unspecified => exact Or.inl h2
    | Revoked => exact Or.inl h2
    | Unchecked =>
      obtain ⟨sc', hEnt', hChk⟩ := h2
      right; refine ⟨⟨sp, .Unchecked, tos, hl, df, opts⟩, sc', ?_⟩
      exact ⟨hEnt, (by intro hc; cases hc), (by intro hc; cases hc), hEnt', hChk⟩
    | Held =>
      obtain ⟨sc', hEnt', hChk⟩ := h2
      right; refine ⟨⟨sp, .Held, tos, hl, df, opts⟩, sc', ?_⟩
      exact ⟨hEnt, (by intro hc; cases hc), (by intro hc; cases hc), hEnt', hChk⟩

    | Withdrawn =>
      obtain ⟨sc', hEnt', hChk⟩ := h2
      right; refine ⟨⟨sp, .Withdrawn, tos, hl, df, opts⟩, sc', ?_⟩
      exact ⟨hEnt, (by intro hc; cases hc), (by intro hc; cases hc), hEnt', hChk⟩

/-- Rechecking an accepted named source that is now absent records withdrawal.
The previous withdrawal mark survives a repeated check of an absent source. -/
theorem QueueRechecked.withdrawn {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}
    {m m' : Meta} {o : UdpLayerSim.Outbound} (h : QueueRechecked s4 s6 a m m')
    (hEntry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df o.options)
    (hTag : o.check = .Held ∨ o.check = .Withdrawn)
    (hNamed : namedSource m.local = true)
    (hFamily : same_family m.local m.remote = ok true)
    (hAbsent : UdpEffect.checkOf s4 s6 a m.local = .Unchecked) :
    m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df o.options := by
  obtain ⟨_, hOutput⟩ := h
  rw [hEntry] at hOutput
  rcases hTag with hHeld | hWithdrawn
  · rw [hHeld] at hOutput
    obtain ⟨_, hOut, hCheck⟩ := hOutput
    rw [← hCheck hFamily, hAbsent, recheckOf, hNamed] at hOut
    exact hOut
  · rw [hWithdrawn] at hOutput
    obtain ⟨_, hOut, hCheck⟩ := hOutput
    rw [← hCheck hFamily, hAbsent, recheckOf, hNamed] at hOut
    exact hOut

/-- A rechecked named source carries its acceptance history whether the
address is still held, has disappeared, or has returned. -/
theorem QueueRechecked.keeps_named {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}
    {m m' : Meta} {o : UdpLayerSim.Outbound} (h : QueueRechecked s4 s6 a m m')
    (hEntry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df o.options)
    (hTag : o.check = .Held ∨ o.check = .Withdrawn)
    (hNamed : namedSource m.local = true)
    (hFamily : same_family m.local m.remote = ok true) :
    ∃ tag, m'.entry = .Outbound o.srcPort tag o.tos o.ttl o.df o.options ∧
      (tag = .Held ∨ tag = .Withdrawn) := by
  have hCheck : UdpEffect.checkOf s4 s6 a m.local = .Held ∨
      UdpEffect.checkOf s4 s6 a m.local = .Unchecked := by
    unfold UdpEffect.checkOf
    split <;> simp
  rcases hCheck with hHeld | hAbsent
  · obtain ⟨_, hOutput⟩ := h
    rw [hEntry] at hOutput
    have tagResult : ∃ tag, m'.entry = .Outbound o.srcPort tag o.tos o.ttl o.df o.options ∧
        recheckOf m.local o.check (UdpEffect.checkOf s4 s6 a m.local) = tag := by
      rcases hTag with hPrior | hPrior
      · rw [hPrior] at hOutput
        obtain ⟨tag, hOut, hRun⟩ := hOutput
        exact ⟨tag, hOut, by rw [hPrior]; exact hRun hFamily⟩
      · rw [hPrior] at hOutput
        obtain ⟨tag, hOut, hRun⟩ := hOutput
        exact ⟨tag, hOut, by rw [hPrior]; exact hRun hFamily⟩
    obtain ⟨tag, hOut, hRun⟩ := tagResult
    rw [hHeld, recheckOf_held] at hRun
    exact ⟨tag, hOut, Or.inl hRun.symm⟩
  · exact ⟨.Withdrawn, h.withdrawn hEntry hTag hNamed hFamily hAbsent, Or.inr rfl⟩

variable {AD : Type} (inst : memory.AddressList AD)

theorem same_family_total (a b : fictionet_core.addresses.Address) : ∃ r, same_family a b = ok r :=
  ⟨_, UdpEffect.same_family_spec a b⟩

/-- What the loop of `check_sources` leaves from entry `seen` on: entries
`met'` as many as `met`, the slots before `seen` as they were, and each
queued entry's slot from `seen` on with at most its source check changed. -/
structure ChecksLoopOut (s4 : U32) (s6 : U128) (ad : AD) (a : UdpEffect.AddressLists)
    (start len entries : Usize)
    (es : List Meta) (seen : Usize) (t : M) (met : Slice Meta) (t' : M) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.check_sources_loop refM mutM inst t start len s4 s6 ad entries seen = ok t'
  /-- The entries written. -/
  metas : refM.as_ref t' = ok met'
  /-- As many entries. -/
  length : met'.length = met.length
  /-- The slots before `seen` keep what they hold. -/
  before : ∀ j, j < seen.val → met'.val[(start.val + j) % entries.val]? =
    met.val[(start.val + j) % entries.val]?
  /-- Each queued entry from `seen` on has at most its source check changed. -/
  after : ∀ j (hj : j < es.length), seen.val ≤ j →
    ∃ m', met'.val[(start.val + j) % entries.val]? = some m' ∧ QueueRechecked s4 s6 a es[j] m'

/-- The loop of `check_sources`: from entry `seen` on, each queued entry's
slot is rewritten with at most its source check changed; the slots before
`seen` keep what they hold. -/
theorem check_sources_loop_spec
    (hM : Lawful refM mutM)
    (s4 : U32) (s6 : U128) (ad : AD) (a : UdpEffect.AddressLists)
    (reads : UdpEffect.ReadsAs inst ad a) (start len entries : Usize)
    (hlen : len.val ≤ entries.val) (hst : 0 < entries.val → start.val < entries.val)
    (hfit : entries.val + entries.val ≤ Usize.max) (es : List Meta) (hes : es.length = len.val) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k →
      seen.val ≤ len.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        met.val[(start.val + j) % entries.val]? = some es[j]) →
      ∃ t' met', ChecksLoopOut refM mutM inst s4 s6 ad a start len entries es seen t met t' met' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle hm hml _
    have hs : seen.val = len.val := by omega
    refine ⟨t, met, {
      call := ?_, metas := hm, length := rfl, before := fun _ _ => rfl,
      after := fun j hj hj' => by omega }⟩
    unfold Queue.check_sources_loop
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle hm hml hslots
    have hlt : seen.val < len.val := by omega
    have hent : 0 < entries.val := by omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := start) (y := seen) (by scalar_tac))
    obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec i2 entries hent
    have hslotlt : slot.val < met.length := by
      rw [hslotv, hml]; exact Nat.mod_lt _ hent
    have hsl : slot.val = (start.val + seen.val) % entries.val := by rw [hslotv, hi2v]
    have hseen : seen.val < es.length := by omega
    have hmeq : met.val[slot.val]'hslotlt = es[seen.val] := by
      have := hslots seen.val hseen (le_refl _)
      rw [← hsl, List.getElem?_eq_getElem hslotlt, Option.some.injEq] at this
      exact this
    obtain ⟨m, hmi, hmv⟩ := ok_of_spec (Slice.index_usize_spec met slot hslotlt)
    obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize)
      (by scalar_tac))
    have hseen1' : seen1.val = seen.val + 1 := by rw [hseen1v]; rfl
    have hm_es : m = es[seen.val] := by rw [hmv, ← hmeq]
    -- slots other than this one are untouched by writing it
    have hother : ∀ j, j < es.length → j ≠ seen.val →
        (start.val + j) % entries.val ≠ slot.val := by
      intro j hj hne
      rw [hsl]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact UdpQueue.mod_ne h (by omega)
      · exact fun e => UdpQueue.mod_ne h (by omega) e.symm
    cases hent' : m.entry with
    | Outbound sp sc tos hl df opts =>
      cases sc
      case Unspecified | Revoked =>
        obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
        set s2 := met.set slot m with hs2
        have hs2l : s2.length = met.length := by rw [hs2]; simp
        have hm2 : refM.as_ref (back s2) = ok s2 := hback s2 hs2l
        have hs2v : ∀ j (hj : j < es.length), seen1.val ≤ j →
            s2.val[(start.val + j) % entries.val]? = some es[j] := by
          intro j hj hj'
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j hj (by omega)
          rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hslots j hj (by omega)
        obtain ⟨t', met', hih⟩ := ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        have hloop := hih.call
        have hml' := hih.length
        have hkeep := hih.before
        have hnew := hih.after
        have hmm : ∀ e, m.entry = e → ({ m with entry := e } : Meta) = m := fun e he => by
          rw [← he]
        refine ⟨t', met', {
          call := ?_, metas := hih.metas, length := by rw [hml', hs2l],
          before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          simp [hc, hi2, hslot, hm, hmi, hent', hmut, hseen1, Slice.index_mut_usize, hmm _ hent']
          exact hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m, ?_, ?_⟩
            · rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
                List.getElem?_set_self (by simpa using hslotlt)]
            · rw [← hm_es]
              exact ⟨rfl, by rw [hent']⟩
          · exact hnew j hj (by omega)
      all_goals
        obtain ⟨scx, hscx, hscxu, hscxr⟩ : ∃ scx, m.entry = .Outbound sp scx tos hl df opts ∧
            scx ≠ .Unspecified ∧ scx ≠ .Revoked := ⟨_, hent', (fun h => by cases h), (fun h => by cases h)⟩
        obtain ⟨fam, hfam⟩ := same_family_total m.local m.remote
        let sc' : SourceCheck :=
          if fam then recheckOf m.local scx (UdpEffect.checkOf s4 s6 a m.local) else .Unchecked
        obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
        set m' : Meta := { m with entry := .Outbound sp sc' tos hl df opts } with hm'def
        set s2 := met.set slot m' with hs2
        have hs2l : s2.length = met.length := by rw [hs2]; simp
        have hm2 : refM.as_ref (back s2) = ok s2 := hback s2 hs2l
        have hs2v : ∀ j (hj : j < es.length), seen1.val ≤ j →
            s2.val[(start.val + j) % entries.val]? = some es[j] := by
          intro j hj hj'
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j hj (by omega)
          rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hslots j hj (by omega)
        obtain ⟨t', met', hih⟩ := ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        have hloop := hih.call
        have hml' := hih.length
        have hkeep := hih.before
        have hnew := hih.after
        refine ⟨t', met', {
          call := ?_, metas := hih.metas, length := by rw [hml', hs2l],
          before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          have hCheck := UdpEffect.check_eq reads s4 s6 m.local
          have hSource := congrArg (fun e : Entry =>
            match e with
            | .Outbound _ source _ _ _ _ => source
            | _ => .Unchecked) (hscx.symm.trans hent')
          simp at hSource
          have hRead := read_recheck_named m.local scx (UdpEffect.checkOf s4 s6 a m.local)
          rw [hSource] at hRead
          simp only [bind_ok] at hRead
          cases fam
          · simp [hc, hi2, hslot, hm, hmi, hent', hfam, hmut, hseen1, Slice.index_mut_usize]
            exact hloop
          · simp only [hc, ↓reduceIte, Bool.false_eq_true, hi2, bind_ok, hslot, hm, hmi, hent', hfam, hCheck]
            erw [hRead]
            simp [hmut, hmi, hseen1, Slice.index_mut_usize]
            simpa [hs2, hm'def, sc', hSource] using hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m', ?_, ?_⟩
            · rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
                List.getElem?_set_self (by simpa using hslotlt)]
            · rw [← hm_es]
              refine ⟨rfl, ?_⟩
              rw [hscx]
              cases scx with
              | Unspecified => exact (hscxu rfl).elim
              | Revoked => exact (hscxr rfl).elim
              | Unchecked | Held | Withdrawn =>
                refine ⟨sc', rfl, ?_⟩
                intro hsf
                rw [hfam, Result.ok.injEq] at hsf
                simp [sc', hsf]
          · exact hnew j hj (by omega)
    | Datagram _ _ _ =>
      obtain ⟨t', met', hih⟩ :=
        ih seen1 t met (by omega) (by omega) hm hml (fun j hj hj' => hslots j hj (by omega))
      have hloop := hih.call
      have hkeep := hih.before
      have hnew := hih.after
      refine ⟨t', met', {
        call := ?_, metas := hih.metas, length := hih.length,
        before := fun j hj => hkeep j (by omega), after := fun j hj hj' => ?_ }⟩
      · unfold Queue.check_sources_loop
        have hc : seen < len := by scalar_tac
        simp only [hc, ↓reduceIte, hi2, bind_ok, hslot, hm, hmi, hent', hseen1]
        exact hloop
      · by_cases hjs : j = seen.val
        · subst hjs
          refine ⟨es[seen.val], ?_, ?_⟩
          · rw [hkeep seen.val (by omega)]
            exact hslots seen.val hseen (le_refl _)
          · rw [← hm_es]
            exact ⟨rfl, by rw [hent']⟩
        · exact hnew j hj (by omega)

/-- What `check_sources` leaves of a queue `q` holding `es`: `q'`, the same
octets, positions and length, holding `es'`, each entry of `es` with at most
its source check changed. -/
structure CheckSourcesOut (q : Queue M P) (es : List Meta) (pay : Slice U8) (s4 : U32) (s6 : U128)
    (ad : AD) (a : UdpEffect.AddressLists) (q' : Queue M P) (es' : List Meta) (met' : Slice Meta) :
    Prop where
  /-- The call. -/
  call : Queue.check_sources refM mutM refP mutP inst q s4 s6 ad = ok q'
  /-- The octets are the same store. -/
  payload : q'.payload = q.payload
  /-- The start is the same. -/
  start : q'.start = q.start
  /-- The length is the same. -/
  len : q'.len = q.len
  /-- The tail is the same. -/
  tail : q'.tail = q.tail
  /-- The queue holds `es'`. -/
  view : View refM refP q' es' met' pay
  /-- Each entry's source is checked again. -/
  rechecked : List.Forall₂ (QueueRechecked s4 s6 a) es es'

/-- `check_sources` leaves the queue holding the same entries but for their
source checks. -/
theorem check_sources_view
    (hM : Lawful refM mutM)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (s4 : U32) (s6 : U128) (ad : AD) (a : UdpEffect.AddressLists)
    (reads : UdpEffect.ReadsAs inst ad a) :
    ∃ q' es' met', CheckSourcesOut refM mutM refP mutP inst q es pay s4 s6 ad a q' es' met' := by
  have hml := slice_len_val met
  obtain ⟨t', met', hlo⟩ :=
    check_sources_loop_spec refM mutM inst hM s4 s6 ad a reads q.start q.len (Slice.len met)
      (by rw [hml]; exact v.room) (by rw [hml]; exact v.start)
      (by rw [hml]; exact v.fitsM) es v.len.symm (q.len.val - 0) 0#usize q.meta met
      (by simp) (by simp) v.hmeta hml.symm
      (fun j hj _ => by rw [hml]; exact v.slots j hj)
  have hloop := hlo.call
  have hm' := hlo.metas
  have hml' := hlo.length
  have hnew := hlo.after
  have hpick : ∀ j (hj : j < es.length), ∃ m', met'.val[(q.start.val + j) % met.length]? = some m' ∧
      QueueRechecked s4 s6 a es[j] m' := fun j hj => by
    rw [← hml]
    obtain ⟨m', hRead, hRechecked⟩ := hnew j hj (Nat.zero_le _)
    exact ⟨m', hRead, hRechecked⟩
  choose f hf using hpick
  set es' := List.ofFn (fun j : Fin es.length => f j.val j.isLt) with hes'
  have hlen' : es'.length = es.length := by simp [hes']
  refine ⟨{ q with «meta» := t' }, es', met', {
    call := ?_, payload := rfl, start := rfl, len := rfl,
    tail := rfl,
    view := ?_, rechecked := ?_ }⟩
  · unfold Queue.check_sources
    simp only [v.hmeta, bind_ok, hloop]
  · have hrun : es'.map run = es.map run := by
      apply List.ext_getElem (by simp [hlen'])
      intro j h1 h2
      simp only [List.getElem_map, hes', List.getElem_ofFn]
      have he := (hf j (by simpa using h2)).2.1
      rw [he]; rfl
    refine {
      hmeta := hm', hpay := v.hpay,
      len := by rw [hlen']; exact v.len, room := by rw [hml']; exact v.room,
      start := by rw [hml']; exact v.start, slots := fun j hj => ?_,
      layout := by rw [hrun]; exact v.layout, fitsP := v.fitsP, fitsM := by rw [hml']; exact v.fitsM }
    have hj' : j < es.length := by rw [← hlen']; exact hj
    rw [hml']
    simp only [hes', List.getElem_ofFn]
    exact (hf j hj').1
  · rw [List.forall₂_iff_get]
    refine ⟨hlen'.symm, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, hes', List.getElem_ofFn]
    exact (hf j h1).2

/-- What `Socket::check_source` leaves of `s`, whose send queue holds `es`:
`s'`, the same port, addresses, receive queue, waiting datagrams, bootstrap mode and
send queue positions, its send queue holding `es'`, each entry of `es` with
at most its source check changed. -/
structure CheckSourceOut (s : Socket M P) (es : List Meta) (pay : Slice U8) (s4 : U32) (s6 : U128)
    (ad : AD) (a : UdpEffect.AddressLists) (s' : Socket M P) (es' : List Meta) (met' : Slice Meta) :
    Prop where
  /-- The call. -/
  call : Socket.check_source refM mutM refP mutP inst s s4 s6 ad = ok s'
  /-- The port is the same. -/
  port : s'.port = s.port
  /-- The address is the same. -/
  address : s'.address = s.address
  /-- The remote is the same. -/
  remote : s'.remote = s.remote
  /-- The receive queue is the same. -/
  rx : s'.rx = s.rx
  /-- As many datagrams wait. -/
  waiting : s'.waiting = s.waiting
  /-- The bootstrap mode is the same. -/
  bootstrap : s'.bootstrap = s.bootstrap
  /-- The send queue's octets are the same store. -/
  tx_payload : s'.tx.payload = s.tx.payload
  /-- Its start is the same. -/
  tx_start : s'.tx.start = s.tx.start
  /-- Its length is the same. -/
  tx_len : s'.tx.len = s.tx.len
  /-- Its tail is the same. -/
  tx_tail : s'.tx.tail = s.tx.tail
  /-- It holds `es'`. -/
  view : View refM refP s'.tx es' met' pay
  /-- Each entry's source is checked again. -/
  rechecked : List.Forall₂ (QueueRechecked s4 s6 a) es es'

/-- `Socket::check_source` changes only the socket's checked flags and the
source checks of its queued sends: its port, addresses, receive queue and
the rest of its send queue stay. -/
theorem check_source_view
    (hM : Lawful refM mutM) (s : Socket M P)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP s.tx es met pay)
    (s4 : U32) (s6 : U128) (ad : AD) (a : UdpEffect.AddressLists)
    (reads : UdpEffect.ReadsAs inst ad a) :
    ∃ s' es' met', CheckSourceOut refM mutM refP mutP inst s es pay s4 s6 ad a s' es' met' := by
  obtain ⟨q', es', met', hqo⟩ := check_sources_view refM mutM refP mutP inst hM v s4 s6 ad a reads
  have hq := hqo.call
  rcases ha : s.address with _ | a'
  · have hc4 := UdpEffect.check_eq reads s4 s6 (.V4 (Array.repeat 4#usize 0#u8))
    have hc6 := UdpEffect.check_eq reads s4 s6 (.V6 (Array.repeat 16#usize 0#u8))
    refine ⟨{ s with
        address := none
        checked4 := UdpEffect.checkOf s4 s6 a (.V4 (Array.repeat 4#usize 0#u8))
        checked6 := UdpEffect.checkOf s4 s6 a (.V6 (Array.repeat 16#usize 0#u8))
        tx := q' }, es', met',
      { call := ?_, port := rfl, address := ha.symm, remote := rfl, rx := rfl, waiting := rfl,
        bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
        tx_tail := hqo.tail, view := hqo.view, rechecked := hqo.rechecked }⟩
    unfold Socket.check_source
    simp [ha, hc4, hc6, hq]
  · have hca := UdpEffect.check_eq reads s4 s6 a'
    rcases a' with o | o
    · refine ⟨{ s with checked4 := UdpEffect.checkOf s4 s6 a (.V4 o), checked6 := SourceCheck.Unchecked, tx := q' }, es', met',
        { call := ?_, port := rfl, address := rfl, remote := rfl, rx := rfl, waiting := rfl,
          bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
          tx_tail := hqo.tail, view := hqo.view, rechecked := hqo.rechecked }⟩
      unfold Socket.check_source
      simp [ha, hca, hq]
    · refine ⟨{ s with checked4 := SourceCheck.Unchecked, checked6 := UdpEffect.checkOf s4 s6 a (.V6 o), tx := q' }, es', met',
        { call := ?_, port := rfl, address := rfl, remote := rfl, rx := rfl, waiting := rfl,
          bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
          tx_tail := hqo.tail, view := hqo.view, rechecked := hqo.rechecked }⟩
      unfold Socket.check_source
      simp [ha, hca, hq]

/-- The IPv4 source check `Socket::check_source` writes for a local address. -/
def checked4Of (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) :
    Option fictionet_core.addresses.Address → SourceCheck
  | none => UdpEffect.checkOf s4 s6 a (.V4 (Array.repeat 4#usize 0#u8))
  | some (.V4 o) => UdpEffect.checkOf s4 s6 a (.V4 o)
  | some (.V6 _) => .Unchecked

/-- The IPv6 source check `Socket::check_source` writes for a local address. -/
def checked6Of (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) :
    Option fictionet_core.addresses.Address → SourceCheck
  | none => UdpEffect.checkOf s4 s6 a (.V6 (Array.repeat 16#usize 0#u8))
  | some (.V4 _) => .Unchecked
  | some (.V6 o) => UdpEffect.checkOf s4 s6 a (.V6 o)

/-- With nothing to send, `Socket::check_source` writes the socket's own two
checks and nothing else. -/
theorem check_source_empty (s : Socket M P) {met : Slice Meta} (metas : refM.as_ref s.tx.meta = ok met)
    (empty : s.tx.len = 0#usize) (s4 : U32) (s6 : U128) {ad : AD} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs inst ad a) :
    Socket.check_source refM mutM refP mutP inst s s4 s6 ad =
      ok { s with checked4 := checked4Of s4 s6 a s.address, checked6 := checked6Of s4 s6 a s.address } := by
  have queue : Queue.check_sources refM mutM refP mutP inst s.tx s4 s6 ad = ok s.tx := by
    unfold Queue.check_sources
    rw [metas, bind_ok]
    unfold Queue.check_sources_loop
    simp [empty]
    rw [← empty]
  have hc4 := UdpEffect.check_eq reads s4 s6
  unfold Socket.check_source
  rcases ha : s.address with _ | o | o <;> simp [hc4, queue, checked4Of, checked6Of]

#print axioms QueueRechecked.keeps_named
#print axioms QueueRechecked.withdrawn
#print axioms push_view
#print axioms check_source_view
#print axioms check_sources_view
#print axioms push_tx_view
#print axioms pop_view
#print axioms front_view
#print axioms front_run_view
#print axioms clear_view

end UdpQueue
