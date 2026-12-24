import RfcFormUdpViews
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Lemmas.Rfc.Verdict
import UdpLayer.Top.AddressList
import UdpLayer.Effect.FindAcquiring
import UdpLayer.Effect.Refuse

/-! # The host's other addresses

`Udp.addresses` holds every address of the host a datagram may go from
besides the interface's (`source4`, `source6`); `0` marks an empty place
(RFC 1122 3.3.4.2).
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

/-- A datagram from `l` to `r` goes from one of `ad`'s addresses, of the
remote's family, never `0` and never a group address: one of its lists, or
any when `ad` has `any_ip` on. -/
def OtherAddr (ad : UdpEffect.AddressLists) :
    fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 u, .V4 _ => core.num.U32.from_be_bytes u ≠ 0#u32 ∧
      UdpEffect.isGroup4 (core.num.U32.from_be_bytes u) = false ∧
      (core.num.U32.from_be_bytes u ∈ ad.v4.val ∨ ad.any_ip = true)
  | .V6 u, .V6 _ => core.num.U128.from_be_bytes u ≠ 0#u128 ∧
      UdpEffect.isGroup6 (core.num.U128.from_be_bytes u) = false ∧
      (core.num.U128.from_be_bytes u ∈ ad.v6.val ∨ ad.any_ip = true)
  | _, _ => False

/-- With `any_ip` off, the other addresses are the listed ones that are not
group addresses. -/
theorem otherAddr_any_ip_off {ad : UdpEffect.AddressLists} (off : ad.any_ip = false)
    (l r : fictionet_core.addresses.Address) :
    OtherAddr ad l r ↔ match l, r with
      | .V4 u, .V4 _ => core.num.U32.from_be_bytes u ≠ 0#u32 ∧
          UdpEffect.isGroup4 (core.num.U32.from_be_bytes u) = false ∧ core.num.U32.from_be_bytes u ∈ ad.v4.val
      | .V6 u, .V6 _ => core.num.U128.from_be_bytes u ≠ 0#u128 ∧
          UdpEffect.isGroup6 (core.num.U128.from_be_bytes u) = false ∧ core.num.U128.from_be_bytes u ∈ ad.v6.val
      | _, _ => False := by
  cases l <;> cases r <;> simp [OtherAddr, off]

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
  · have hbr := UdpEffect.bootstrap_mode_acquiring_to_run acquiring
    refine ⟨none, UdpEffect.find_acquiring_of_run (.off hbr),
      { some_iff := by simp [acquiringOf], held := fun j h => by cases h }⟩
  · have hbr := UdpEffect.bootstrap_mode_acquiring_to_run acquiring
    let memA : memory.Memory X M P R AD := { mem with BOOTSTRAP := ok .Acquiring }
    obtain ⟨r, hloop⟩ := Loop.LoopFirst.exists_of_step (n := n)
      (Skip := UdpEffect.FindAcquiringSkip memA self.rows port)
      (Hit := UdpEffect.FindAcquiringHit memA self.rows port)
      (dflt := none) (start := 0#usize) (fun i _ _ => by
        obtain ⟨o, ho⟩ := hrow i
        rcases o with _ | s
        · exact Or.inl (.empty ho)
        · cases hcond : ((s.port = port) && (port != 0#u16)) &&
              UdpEffect.isBootstrapAcquiring s.bootstrap with
          | true => exact Or.inr ⟨some i, .found ho hcond⟩
          | false => exact Or.inl (.mismatch ho hcond))
    refine ⟨r, UdpEffect.find_acquiring_of_run (.on hbr hn hloop), ?_⟩
    match hloop with
    | .none (all := hall) =>
      refine { some_iff := ?_, held := fun j h => by cases h }
      simp only [Option.isSome_none, Bool.false_eq_true, acquiringOf, true_and, false_iff]
      rintro ⟨j, s, hat⟩
      have hsk := hall j (by simp) hat.below
      match hsk with
      | .empty (row := hnone) =>
        dsimp only [memA] at hnone
        have hrow' := hat.row; rw [hnone] at hrow'; simp at hrow'
      | .mismatch (sk := s') (row := hsome) (no_hit := hno) =>
        dsimp only [memA] at hsome
        have hrow' := hat.row
        rw [hsome, Result.ok.injEq, Option.some.injEq] at hrow'; subst s'
        simp [hat.port_eq, hat.port_ne, hat.acquiring, UdpEffect.isBootstrapAcquiring] at hno
    | .hit (i := idx) (below := hbelow) (at_i := hat) .. =>
      have hh := hat
      match hh with
      | .found (sk := s) (row := hsome) (hit := hhit) =>
        dsimp only [memA] at hsome
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
        obtain ⟨⟨hpe, hpn⟩, hac⟩ := hhit
        have hac' : s.bootstrap = .Acquiring := by
          cases hb : s.bootstrap <;> simp [hb, UdpEffect.isBootstrapAcquiring] at hac ⊢
        refine { some_iff := ?_, held := fun j hj => ?_ }
        · simp only [Option.isSome_some, acquiringOf, true_and, true_iff]
          exact ⟨idx, s, { below := hbelow, row := hsome, port_eq := hpe, port_ne := hpn, acquiring := hac' }⟩
        · cases Option.some.inj hj
          exact ⟨s, { below := hbelow, row := hsome, port_eq := hpe, port_ne := hpn, acquiring := hac' }⟩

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
      (c = true ↔ (bootOf m.entry && acquiringOf b) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m) := by
  obtain ⟨r, hr, hans⟩ := find_acquiring_spec mem b self hmode
    (portOfEntry m.entry) n hn hrow
  unfold Udp.boots
  rw [unspecified_source_spec mem b m self.bootstrap hmode]
  cases hu : (unspecOf m.entry && acquiringOf b)
  · refine ⟨false, by simp, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hb _
    rw [unspecOf_of_bootOf hb] at hu
    cases hu
  · have hacq : acquiringOf b = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
    rcases hm : m.entry with ⟨_, sc, _, _, _⟩ | _
    · cases sc
      · rw [hm] at hu; simp [unspecOf] at hu
      · rw [hm] at hu; simp [unspecOf] at hu
      · cases hbs : bootSendOf .Acquiring m.local m.remote
        · exact ⟨false, by simp [bootstrap_send_eq, hbs], by simp [BootsNow, hbs]⟩
        · refine ⟨r.isSome, ?_, ?_⟩
          · rw [hm] at hr; simp only [portOfEntry] at hr; simp [bootstrap_send_eq, hbs, hr]
          · rw [hans.some_iff]; simp [BootsNow, hbs, hacq, bootOf]
      · exact ⟨false, by simp, by simp [bootOf]⟩
      · rw [hm] at hu; simp [unspecOf] at hu
    · rw [hm] at hu; simp [unspecOf] at hu

/-- What `sendable_unspecified` answers once the memory's bound has a value. -/
theorem sendable_unspecified_spec (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o) :
    ∃ c, Udp.sendable_unspecified { mem with BOOTSTRAP := ok b } self m = ok c ∧
      (c = true ↔ (bootOf m.entry && acquiringOf b) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m ∧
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
      ok { self with rows := back (some { s with tx := q', wait_v6 := .None }) } :=
  (UdpLayerSim.refuse_effect mem self at' _).mpr (.popped hrm hpop)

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

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `boots` of an entry without the mark, or in a memory whose sockets may
not hold the permission: no. -/
theorem boots_false_of (s : Udp X M P R AD)
    (m : Meta) (h : unspecified_source mem m s.bootstrap = ok false) : Udp.boots mem s m = ok false := by
  unfold Udp.boots; simp [h]

/-- `first_boots` is `boots` of the first queued entry. -/
theorem first_boots_of {s : Udp X M P R AD} {at_ : Usize} {m : Meta} {b : Bool}
    (first : Udp.first mem s at_ = ok (some m)) (boots : Udp.boots mem s m = ok b) :
    Udp.first_boots mem s at_ = ok b := by
  unfold Udp.first_boots
  rw [first, bind_ok]
  exact boots

end UdpLayerSim
