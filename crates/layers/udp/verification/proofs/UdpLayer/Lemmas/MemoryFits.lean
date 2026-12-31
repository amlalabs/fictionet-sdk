import UdpLayer.Effect.QueueClear
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Top.Limits
import UdpLayer.Top.QueuesFit

/-! # Whether a socket can have two queues

`memory_fits` answers for two queues whose storage can be read (`memory_fits_read`), and answers only for those
(`memory_fits_reads`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

variable (refM refP) in
/-- The storage of the queues `rx` and `tx` reads as the slices `o`. -/
structure ReadAs (rx tx : Queue M P) (o : QueueSlices) : Prop where
  rx_meta : refM.as_ref rx.meta = ok o.rxm
  rx_payload : refP.as_ref rx.payload = ok o.rxp
  tx_meta : refM.as_ref tx.meta = ok o.txm
  tx_payload : refP.as_ref tx.payload = ok o.txp

/-- Both queues have one size, which a socket's queues can have. -/
structure QueueSlices.Fit (o : QueueSlices) : Prop where
  entries : o.txm.length = o.rxm.length
  octets : o.txp.length = o.rxp.length
  size : SizeFits o.rxm.length o.rxp.length
  entries_half : o.rxm.length ≤ Usize.max / 2
  octets_half : o.rxp.length ≤ Usize.max / 2

/-- Storage that can be read shows its slices. -/
theorem ReadAs.of_lawful (metas : Machines.Storage.SliceLawful refM mutM) (payloads : Machines.Storage.SliceLawful refP mutP)
    (rx tx : Queue M P) : ∃ o, ReadAs refM refP rx tx o :=
  have ⟨_, _, rx_meta, _⟩ := metas rx.meta
  have ⟨_, _, rx_payload, _⟩ := payloads rx.payload
  have ⟨_, _, tx_meta, _⟩ := metas tx.meta
  have ⟨_, _, tx_payload, _⟩ := payloads tx.payload
  ⟨⟨_, _, _, _⟩, rx_meta, rx_payload, tx_meta, tx_payload⟩

/-- Emptying the queues keeps their storage. -/
theorem ReadAs.cleared {rx tx : Queue M P} {o : QueueSlices} (reads : ReadAs refM refP rx tx o) :
    ReadAs refM refP (UdpQueue.cleared rx) (UdpQueue.cleared tx) o :=
  ⟨reads.rx_meta, reads.rx_payload, reads.tx_meta, reads.tx_payload⟩

/-- Such slices are those of a socket whose queues have one size (`QueuesFit`), and back. -/
theorem QueuesFit.of_fit {sock : Socket M P} {o : QueueSlices} (reads : ReadAs refM refP sock.rx sock.tx o) (fit : o.Fit) :
    QueuesFit refM refP sock o.rxm.length o.rxp.length (Usize.max / 2) o where
  __ := reads
  rx_entries := rfl
  rx_meta_half := fit.entries_half
  tx_entries := fit.entries
  tx_meta_half := fit.entries ▸ fit.entries_half
  rx_bytes := rfl
  rx_payload_half := fit.octets_half
  tx_bytes := fit.octets
  tx_payload_half := fit.octets ▸ fit.octets_half

theorem QueuesFit.fit {sock : Socket M P} {entries octets : Nat} {o : QueueSlices}
    (fits : QueuesFit refM refP sock entries octets (Usize.max / 2) o) (size : SizeFits entries octets) :
    ReadAs refM refP sock.rx sock.tx o ∧ o.Fit := by
  obtain ⟨rxm, rxp, txm, txp, rfl, half, places, _, rfl, half', many, _⟩ := fits
  exact ⟨⟨rxm, rxp, txm, txp⟩, places, many, size, half, half'⟩

/-- The queues of a socket bound to nothing hold the octets that `rfc/udp` has for it. -/
theorem SocketIs.of_fit {sock : Socket M P} {o : QueueSlices} (reads : ReadAs refM refP sock.rx sock.tx o) (fit : o.Fit)
    (port : sock.port = 0#u16) : SocketIs refM refP sock { octets := o.rxp.length } := by
  have size := fit.size
  have none_ : o.rxm.length = 0 ↔ o.rxp.length = 0 := by simp only [SizeFits] at size; omega
  exact { rx := ⟨_, _, reads.rx_meta, reads.rx_payload, rfl, none_⟩
          tx := ⟨_, _, reads.tx_meta, reads.tx_payload, fit.octets, fit.entries ▸ none_⟩
          port := by rw [port]; rfl
          least := size.imp And.right And.right
          bound := fun bound => absurd port bound }

theorem memory_fits_read {rx tx : Queue M P} {o : QueueSlices} (reads : ReadAs refM refP rx tx o) :
    ∃ fits, memory.memory_fits refM mutM refP mutP rx tx = ok fits ∧ (fits = true ↔ o.Fit) := by
  obtain ⟨half, halves, most⟩ := half_max
  simp only [memory.memory_fits, Queue.sizes, reads.rx_meta, reads.rx_payload, reads.tx_meta, reads.tx_payload,
    memory.QueueSizes.fit, memory.QueueSizes.none, halves, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  have least := UdpLayerTop.min_receive_buffer_val
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv,
    ge_iff_le, gt_iff_lt, UdpLayerRfc.slice_len_val, least, most]
  constructor
  · intro fits
    constructor <;> grind [SizeFits]
  · rintro ⟨_, _, size, _, _⟩
    grind [SizeFits]

theorem memory_fits_reads {rx tx : Queue M P} {fits : Bool}
    (run : memory.memory_fits refM mutM refP mutP rx tx = ok fits) : ∃ o, ReadAs refM refP rx tx o := by
  obtain ⟨_, sizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sizes', _⟩ := Library.bind_ok_inv run
  obtain ⟨_, rxm, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, rxp, _⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, txm, sizes'⟩ := Library.bind_ok_inv sizes'
  obtain ⟨_, txp, _⟩ := Library.bind_ok_inv sizes'
  exact ⟨⟨_, _, _, _⟩, rxm, rxp, txm, txp⟩

variable {R : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}

variable (refM refP rowsI) in
/-- The place `i` holds a socket whose queues suit it. -/
def Suits (rows : R) (i : Usize) : Prop :=
  ∃ sock o, rowsI.row rows i = ok (some sock) ∧ ReadAs refM refP sock.rx sock.tx o ∧ o.Fit

/-- `queues_fit` says that every place holds a socket whose queues suit it. -/
theorem queues_fit_true {rows : R} {count : Usize} (counted : rowsI.count rows = ok count)
    (run : memory.queues_fit refM mutM refP mutP rowsI rows = ok true) (i : Usize) (inside : i.val < count.val) :
    Suits refM refP rowsI rows i := by
  rw [memory.queues_fit, counted, Std.bind_ok] at run
  have from_ : ∀ (k : Nat) (at_ : Usize), count.val - at_.val = k →
      memory.queues_fit_loop refM mutM refP mutP rowsI rows count at_ = ok true → at_.val ≤ i.val →
      Suits refM refP rowsI rows i := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro at_ left run before
      rw [memory.queues_fit_loop, ite_eq_left (show at_ < count by scalar_tac)] at run
      obtain ⟨_ | sock, read, run⟩ := Library.bind_ok_inv run
      · cases Library.ok_inj run
      obtain ⟨_ | _, fit, run⟩ := Library.bind_ok_inv run
      · cases Library.ok_inj run
      obtain ⟨next, more, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, added, value⟩ := usize_succ at_ count (by omega)
      obtain rfl := Library.ok_inj (more.symm.trans added)
      by_cases here : i = at_
      · subst here
        obtain ⟨o, reads⟩ := memory_fits_reads fit
        obtain ⟨_, fit', is⟩ := memory_fits_read (mutM := mutM) (mutP := mutP) reads
        exact ⟨sock, o, read, reads, is.mp (Library.ok_inj (fit'.symm.trans fit))⟩
      · have : i.val ≠ at_.val := fun same_ => here (UScalar.eq_of_val_eq same_)
        exact ih next (by omega) run (by omega)
  exact from_ _ 0#usize rfl run (by simp)

/-- On rows whose queues can be read `queues_fit` answers, and `true` where every place holds a socket whose queues suit
it. -/
theorem queues_fit_returns {rows : R} {count : Usize} (counted : rowsI.count rows = ok count)
    (reads : ∀ i, ∃ slot, rowsI.row rows i = ok slot)
    (slices : ∀ (i : Usize) sock, i.val < count.val → rowsI.row rows i = ok (some sock) →
      ∃ o, ReadAs refM refP sock.rx sock.tx o) :
    ∃ fits, memory.queues_fit refM mutM refP mutP rowsI rows = ok fits ∧
      ((∀ i : Usize, i.val < count.val → Suits refM refP rowsI rows i) → fits = true) := by
  rw [memory.queues_fit, counted, Std.bind_ok]
  have from_ : ∀ (k : Nat) (at_ : Usize), count.val - at_.val = k →
      ∃ fits, memory.queues_fit_loop refM mutM refP mutP rowsI rows count at_ = ok fits ∧
        ((∀ i : Usize, i.val < count.val → Suits refM refP rowsI rows i) → fits = true) := by
    intro k
    induction k with
    | zero =>
      intro at_ left
      rw [memory.queues_fit_loop, ite_eq_right (show ¬ at_ < count by scalar_tac)]
      exact ⟨_, rfl, fun _ => rfl⟩
    | succ k ih =>
      intro at_ left
      have inside : at_.val < count.val := by omega
      obtain ⟨next, added, value⟩ := usize_succ at_ count inside
      obtain ⟨slot, read⟩ := reads at_
      rw [memory.queues_fit_loop, ite_eq_left (show at_ < count from inside), read, Std.bind_ok]
      cases slot with
      | none =>
        refine ⟨false, rfl, fun all => ?_⟩
        obtain ⟨_, _, read', _⟩ := all at_ inside
        cases Library.ok_inj (read.symm.trans read')
      | some sock =>
        obtain ⟨o, reads⟩ := slices at_ sock inside read
        obtain ⟨fits, fit, is⟩ := memory_fits_read (mutM := mutM) (mutP := mutP) reads
        simp only [fit, added, Std.bind_ok]
        cases fits with
        | true => exact ih next (by omega)
        | false =>
          refine ⟨false, rfl, fun all => is.mpr ?_⟩
          obtain ⟨_, _, read', reads', fit⟩ := all at_ inside
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
          cases o; cases ‹QueueSlices›
          obtain rfl := Library.ok_inj (reads.rx_meta.symm.trans reads'.rx_meta)
          obtain rfl := Library.ok_inj (reads.rx_payload.symm.trans reads'.rx_payload)
          obtain rfl := Library.ok_inj (reads.tx_meta.symm.trans reads'.tx_meta)
          obtain rfl := Library.ok_inj (reads.tx_payload.symm.trans reads'.tx_payload)
          exact fit
  exact from_ _ 0#usize rfl

end UdpLayerSim
