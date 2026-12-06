import RfcFormUdpViews
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Lemmas.Rfc.Verdict

/-! # The host's other addresses

`Udp.addresses` holds every address of the host a datagram may go from
besides the interface's (`source4`, `source6`); `0` marks an empty place
(RFC 1122 3.3.4.2). `held4` and `held6` find a nonzero address among them.
UDP checks a queued datagram's source against them when it is queued and when
the host's addresses change (`check`), and keeps the answer in the entry
(`Entry::Outbound`'s `source`). `sendable_spec`, `boots_spec`,
`find_acquiring_spec` and `refuse_spec` state the send checks that read that
answer; `Dropped` is the send queues across the drops. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

theorem held4_loop_spec (xs : Std.Array U32 4#usize) (a : U32) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ b, held4_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u32 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hlen : xs.val.length = 4 := xs.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held4_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt' : at'.val < xs.length := by simp [hlen]; scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Std.Array.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u32) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

theorem held6_loop_spec (xs : Std.Array U128 4#usize) (a : U128) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ b, held6_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u128 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hlen : xs.val.length = 4 := xs.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held6_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt' : at'.val < xs.length := by simp [hlen]; scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Std.Array.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u128) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

/-- `held4` finds `a` among the host's IPv4 addresses, `0` never. -/
theorem held4_spec (xs : Std.Array U32 4#usize) (a : U32) :
    ∃ b, held4 xs a = ok b ∧ (b = true ↔ a ≠ 0#u32 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held4_loop_spec xs a 4 0#usize rfl
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- The same for IPv6. -/
theorem held6_spec (xs : Std.Array U128 4#usize) (a : U128) :
    ∃ b, held6 xs a = ok b ∧ (b = true ↔ a ≠ 0#u128 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held6_loop_spec xs a 4 0#usize rfl
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- A datagram from `l` to `r` goes from one of `ad`'s addresses, of the
remote's family, never `0`. -/
def OtherAddr (ad : memory.Addresses) :
    fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 u, .V4 _ => core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ ad.v4.val
  | .V6 u, .V6 _ =>
      core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ ad.v6.val
  | _, _ => False

/-- Whether a queued entry's source was checked to be one of the host's
addresses (`Entry::Outbound`'s `source`). -/
def checkedOf : Entry → Bool
  | .Outbound _ .Held _ _ _ => true
  | _ => false

/-- The Source Port a queued entry was queued from. -/
def portOfEntry : Entry → U16
  | .Outbound sp _ _ _ _ => sp
  | .Datagram _ _ _ => 0#u16

/-- `sendable`: the source checked when the datagram was queued, or
`source_ok`, and the datagram fits. -/
theorem sendable_eq
    (self : Udp X M P R AD) (m : Meta) :
    Udp.sendable mem self m =
      if checkedOf m.entry then fits_family m.remote m.len self.size4_max self.size6_max
      else (do
        let b ← source_ok m.local m.remote self.source4 self.source6
        if b then fits_family m.remote m.len self.size4_max self.size6_max else ok false) := by
  unfold Udp.sendable
  cases m.entry with
  | Outbound _ sc _ _ _ => cases sc <;> simp [checkedOf]
  | Datagram _ _ _ => simp [checkedOf]

/-- What `sendable` answers: the source was checked when the datagram was
queued (`checkedOf`) or `source_ok` accepts it, and the datagram fits
(`fits_family`). -/
theorem sendable_iff
    (self : Udp X M P R AD) (m : Meta) (b : Bool)
    (h : Udp.sendable mem self m = ok b) :
    b = true ↔ ((checkedOf m.entry = true ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
      fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  rw [sendable_eq] at h
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
  rw [hf] at h ⊢
  rw [hc]
  cases hck : checkedOf m.entry
  · rw [hc] at h
    cases c
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
  · simp only [hck, ↓reduceIte, Result.ok.injEq] at h
    subst h; simp

/-- `sendable` always answers. -/
theorem sendable_spec
    (self : Udp X M P R AD) (m : Meta) :
    ∃ b, Udp.sendable mem self m = ok b ∧
      (b = true ↔ ((checkedOf m.entry = true ∨
          source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true)) := by
  have hex : ∃ b, Udp.sendable mem self m = ok b := by
    obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
    obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
    rw [sendable_eq, hf, hc]
    cases checkedOf m.entry <;> cases c <;> simp
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, sendable_iff mem self m b hb⟩

/-- A socket among the first `n` rows of `t`, bound to `port` (not zero),
holds the bootstrap permission. -/
def AcqRow (t : R) (n : Usize)
    (port : U16) : Prop :=
  ∃ j s, AcqAt rowsI t n port j s

/-- `find_acquiring`'s loop from `at'` answered row `j`: at or after `at'`,
below `count`, a socket bound to `port` (not zero) holding the permission. -/
structure FoundAcquiring (t : R) (port : U16) (count at' j : Usize) : Prop where
  /-- At or after where the loop started. -/
  from_at : at'.val ≤ j.val
  /-- Below the count, holding such a socket. -/
  found : ∃ s, AcqAt mem.fictionet_corelayerRowsSelf_RowsSocketInst t count port j s

/-- What `find_acquiring` answered, `r`: a row exactly when the memory's
sockets may hold the permission (`b`) and one among the first `n` rows of `t`
bound to `port` holds it, and such a row when it answered one. -/
structure AcquiringAnswer (t : R) (n : Usize) (port : U16) (b : Bootstrap) (r : Option Usize) :
    Prop where
  /-- It answered a row exactly when one holds the permission. -/
  some_iff : r.isSome = true ↔ acquiringOf b = true ∧ AcqRow rowsI t n port
  /-- The row it answered holds it. -/
  held : ∀ j, r = some j → ∃ s, AcqAt rowsI t n port j s

theorem find_acquiring_loop_spec
    (t : R) (port : U16) (count : Usize) (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_acquiring_loop mem t port count at' = ok r ∧
        match r with
        | some j => FoundAcquiring mem t port count at' j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) → ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.find_acquiring_loop]
      have : ¬ at' < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro j hj hj' s _ _
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < count := by scalar_tac
    obtain ⟨o, ho⟩ := hrow at'
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
      have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, hr, hm⟩ := ih at1 (by omega)
    have hnext : ∀ (hn : ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) →
        ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring)),
        match r with
        | some j => FoundAcquiring mem t port count at' j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
              ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
      intro hn
      rcases r with _ | j
      · intro j hj hj' s hs
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact hn s hs
        · exact hm j (by omega) hj' s hs
      · exact { from_at := (by have := hm.from_at; omega), found := hm.found }
    rcases o with _ | s
    · refine ⟨r, ?_, hnext (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.find_acquiring_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hr]
    · by_cases hT : s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
      · have hat : AcqAt mem.fictionet_corelayerRowsSelf_RowsSocketInst t count port at' s :=
          { below := hlt, row := ho, port_eq := hT.1, port_ne := hT.2.1, acquiring := hT.2.2 }
        refine ⟨some at', ?_, { from_at := le_refl _, found := ⟨s, hat⟩ }⟩
        rw [Udp.find_acquiring_loop]
        obtain ⟨h1, h2, h3⟩ := hT
        simp [hlt, ho, h1, h2, h3]
      · refine ⟨r, ?_, hnext (fun s' hs' => by rw [ho] at hs'; simp at hs'; subst hs'; exact hT)⟩
        rw [Udp.find_acquiring_loop]
        have hcond : ¬ (((s.port = port) && (port != 0#u16)) &&
            (match s.bootstrap with | .Off => false | .Acquiring => true)) = true := by
          intro hc
          apply hT
          cases hb : s.bootstrap <;> simp_all
        cases hb : s.bootstrap <;> simp_all

/-- What `find_acquiring` answers once the memory's bound has a value: a
socket bound to `port` holding the permission, in a memory whose sockets may
hold it, or none. -/
theorem find_acquiring_spec
    (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (port : U16) (n : Usize) (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o) :
    ∃ r, Udp.find_acquiring ({ mem with BOOTSTRAP := ok b } :
        memory.Memory X M P R AD) self port = ok r ∧
      AcquiringAnswer mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n port b r := by
  have acquiring := bootstrap_acquiring_spec mem b self.bootstrap hmode
  cases b
  · refine ⟨none, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf],
      { some_iff := by simp [acquiringOf], held := fun j h => by cases h }⟩
  · obtain ⟨r, hr, hm⟩ := find_acquiring_loop_spec (X := X) ({ mem with BOOTSTRAP := ok .Acquiring }) self.rows port n hrow n.val 0#usize (by simp)
    refine ⟨r, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf, hn, hr],
      { some_iff := ?_, held := ?_ }⟩
    · rcases r with _ | j
      · simp only [Option.isSome_none, Bool.false_eq_true, acquiringOf, true_and, false_iff]
        rintro ⟨j, s, hat⟩
        exact hm j (by simp) hat.below s hat.row ⟨hat.port_eq, hat.port_ne, hat.acquiring⟩
      · simp only [Option.isSome_some, acquiringOf, true_and, true_iff]
        obtain ⟨s, hat⟩ := hm.found
        exact ⟨j, s, hat⟩
    · intro j hj
      subst hj
      exact hm.found

/-- A datagram queued from 0.0.0.0 under the permission goes from there now:
to 255.255.255.255, and the socket bound to the port it was queued from holds
the permission. -/
def BootsNow (t : R) (n : Usize)
    (m : Meta) : Prop :=
  bootSendOf .Acquiring m.local m.remote = true ∧ AcqRow rowsI t n (portOfEntry m.entry)

/-- What `boots` answers once the memory's bound has a value. -/
theorem boots_spec (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o) :
    ∃ c, Udp.boots { mem with BOOTSTRAP := ok b } self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m) := by
  obtain ⟨r, hr, hans⟩ := find_acquiring_spec mem b self hmode
    (portOfEntry m.entry) n hn hrow
  unfold Udp.boots
  rw [unspecified_source_spec mem b m self.bootstrap hmode]
  cases hu : (unspecOf m.entry && acquiringOf b)
  · exact ⟨false, by simp, by simp⟩
  · have hacq : acquiringOf b = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
    cases hbs : bootSendOf .Acquiring m.local m.remote
    · refine ⟨false, ?_, by simp [BootsNow, hbs]⟩
      rcases hm : m.entry with _ | _ <;> simp [bootstrap_send_eq, hbs]
    · refine ⟨r.isSome, ?_, ?_⟩
      · rcases hm : m.entry with _ | _ <;>
          (rw [hm] at hr; simp only [portOfEntry] at hr; simp [bootstrap_send_eq, hbs, hr])
      · rw [hans.some_iff]; simp [BootsNow, hbs, hacq]

/-- What `sendable_unspecified` answers once the memory's bound has a value. -/
theorem sendable_unspecified_spec (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o) :
    ∃ c, Udp.sendable_unspecified { mem with BOOTSTRAP := ok b } self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  unfold Udp.sendable_unspecified
  obtain ⟨c, hc, hcv⟩ := boots_spec mem b self hmode m n hn hrow
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  rw [hc]
  cases c
  · exact ⟨false, by simp, by simp only [Bool.false_eq_true, false_iff]; intro h; exact absurd (hcv.2 ⟨h.1, h.2.1⟩) (by simp)⟩
  · refine ⟨f, by simp [hf], ?_⟩
    rw [hf]
    constructor
    · intro h; subst h; exact ⟨(hcv.1 rfl).1, (hcv.1 rfl).2, rfl⟩
    · rintro ⟨-, -, h⟩; simpa using h

theorem refuse_spec
    (self : Udp X M P R AD) (at' : Usize) (s : Socket M P) (back : Option (Socket M P) → R)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows at' = ok (some s, back)) (q' : Queue M P)
    (hpop : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx = ok q') :
    Udp.refuse mem self at' =
      ok { self with rows := back (some { s with tx := q' }) } := by
  unfold Udp.refuse
  simp [hrm, hpop]

/-- `s1` is socket `s0` with some of the first datagrams of its send queue
dropped, each one that `unsendable` holds of. -/
structure Dropped (unsendable : Meta → Prop)
    (s0 s1 : Socket M P) : Prop where
  /-- The port is the same. -/
  port : s1.port = s0.port
  /-- The address is the same. -/
  address : s1.address = s0.address
  /-- The receive queue is the same. -/
  rx : s1.rx = s0.rx
  /-- The send queue's entries are the same store. -/
  metas : s1.tx.meta = s0.tx.meta
  /-- Its octets are the same store. -/
  payload : s1.tx.payload = s0.tx.payload
  /-- It holds no more datagrams. -/
  len_le : s1.tx.len.val ≤ s0.tx.len.val
  /-- The start moved past the dropped datagrams, each one `unsendable`. -/
  drops : ∀ met, refM.as_ref s0.tx.meta = ok met →
    (s1.tx.len.val ≠ 0 →
      s1.tx.start.val = (s0.tx.start.val + (s0.tx.len.val - s1.tx.len.val)) % met.length) ∧
    ∀ k, k < s0.tx.len.val - s1.tx.len.val → ∀ m ∈ met.val[(s0.tx.start.val + k) % met.length]?,
      unsendable m

end UdpLayerRfc
