import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Names.NameBytes
import DnsEngine.Effect.Responder.Store.Put

/-! # `data::write_data` and `data::write_soa`, the one place proofs read them

Each writes a record's RDATA to the front of a buffer: `dataOctets`, the
octets of a `Data`, and `soaOctets`, those of a `Soa`, with every name in
line. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib DnsEffect.Names

set_option autoImplicit false

namespace DnsEffect.Responder.Store

/-- `write` writes `octets` to the front of its buffer or refuses. -/
def Fills (write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8))
    (octets : List U8) : Prop :=
  ∀ {out w out'}, write out = ok (w, out') → Written out.length octets w out'

/-- A character string (RFC 1035 3.3): its length octet, then the text. -/
def textOctets (text : Slice U8) : List U8 := UScalar.cast .U8 (Slice.len text) :: text.val

/-- The RDATA octets of `d`. -/
def dataOctets : records.Data → List U8
  | .A address => address.octets.val
  | .Aaaa address => address.octets.val
  | .Ns nm | .Cname nm | .Ptr nm => (nameBytes nm).val
  | .Mx preference exchange => (core.num.U16.to_be_bytes preference).val ++ (nameBytes exchange).val
  | .Srv priority weight port target =>
    (core.num.U16.to_be_bytes priority).val ++ (core.num.U16.to_be_bytes weight).val ++
      (core.num.U16.to_be_bytes port).val ++ (nameBytes target).val
  | .Txt texts => texts.val.flatMap textOctets
  | .Other _ octets => octets.val

/-- The RDATA octets of `soa`. -/
def soaOctets (soa : records.Soa) : List U8 :=
  (nameBytes soa.primary).val ++ (nameBytes soa.mailbox).val ++
    [soa.serial, soa.refresh_s, soa.retry_s, soa.expire_s, soa.minimum_s].flatMap
      fun n => (core.num.U32.to_be_bytes n).val

/-- `write_texts` from text `i` on, the ones before it written. A text
written is at most 255 octets long. -/
private theorem write_texts_fills (texts : Slice (Slice U8)) {L : Nat} :
    ∀ (left : Nat) (i at_ : Usize) (out : Slice U8) {w out'}, texts.length - i.val = left →
      responder.data.write_texts_loop (core.convert.AsRefShared (Slice.Insts.CoreConvertAsRefSlice U8))
        texts out at_ i = ok (w, out') →
      Written L ((texts.val.take i.val).flatMap textOctets) (.Ok at_) out →
      Written L (texts.val.flatMap textOctets) w out' := by
  intro left
  induction left with
  | zero =>
    intro i at_ out w out' done run before
    have all : ¬ i < Slice.len texts := by scalar_tac
    unfold responder.data.write_texts_loop at run
    simp only [all, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    rwa [List.take_of_length_le (by simp only [Slice.length] at done; omega)] at before
  | succ left ih =>
    intro i at_ out w out' more run before
    have here : i < Slice.len texts := by scalar_tac
    have inside : i.val < texts.val.length := by simp only [Slice.length] at more; omega
    unfold responder.data.write_texts_loop at run
    simp only [here, ↓reduceIte] at run
    obtain ⟨t, read, run⟩ := bind_ok_iff.mp run
    have read := (DnsEffect.Lib.slice_index_iff _ _ _).mp read
    simp only [core.convert.AsRefShared, core.convert.AsRefShared.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, bind_ok] at run
    split at run
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
      exact ⟨before.length_eq, by simp⟩
    · simp only [lift, bind_ok] at run
      refine put_try run before fun _ _ one run => put_try run one fun v out2 two run => ?_
      obtain ⟨i1, next, i1_eq⟩ := Library.usize_add_ok i 1#usize (by scalar_tac)
      rw [next, bind_ok] at run
      refine ih i1 v out2 (by simp at i1_eq; omega) run ?_
      have grown : texts.val.take i1.val = texts.val.take i.val ++ [t] := by
        rw [i1_eq, show (1#usize).val = 1 from rfl, List.take_add_one, read]; rfl
      simpa [grown, textOctets] using two

theorem write_data_fills (d : records.Data) : Fills (responder.data.write_data d) (dataOctets d) := by
  intro out w out' run
  have start := Written.start out
  unfold responder.data.write_data at run
  cases d with
  | A _ | Aaaa _ | Ns _ | Cname _ | Ptr _ | Other _ _ =>
    simp only [core.net.ip_addr.Ipv4Addr.impl.octets, core.net.ip_addr.Ipv6Addr.impl.octets,
      name_bytes_eq, lift, bind_ok] at run
    simpa [dataOctets] using put_written start run
  | Mx _ _ =>
    simp only [name_bytes_eq, lift, bind_ok] at run
    have all := put_try run start fun _ _ one run => put_written one run
    simpa [dataOctets] using all
  | Srv _ _ _ _ =>
    simp only [name_bytes_eq, lift, bind_ok] at run
    have all := put_try run start fun _ _ one run => put_try run one fun _ _ two run =>
      put_try run two fun _ _ three run => put_written three run
    simpa [dataOctets] using all
  | Txt texts => exact write_texts_fills texts _ _ _ _ rfl run (by simpa using start)

theorem write_soa_fills (soa : records.Soa) : Fills (responder.data.write_soa soa) (soaOctets soa) := by
  intro out w out' run
  unfold responder.data.write_soa at run
  simp only [name_bytes_eq, lift, bind_ok] at run
  have all := put_try run (.start out) fun _ _ one run => put_try run one fun _ _ two run =>
    put_try run two fun _ _ three run => put_try run three fun _ _ four run =>
      put_try run four fun _ _ five run => put_try run five fun _ _ six run => put_written six run
  simpa [soaOctets] using all

/-- `write` writes `octets` when there is room. -/
def Takes (write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)) (octets : List U8) : Prop :=
  ∀ out : Slice U8, octets.length ≤ out.length → ∃ n out', write out = ok (.Ok n, out')

theorem write_a_takes (address : core.net.ip_addr.Ipv4Addr) :
    Takes (responder.data.write_data (.A address)) (dataOctets (.A address)) := fun out room => by
  unfold responder.data.write_data
  simp only [core.net.ip_addr.Ipv4Addr.impl.octets, lift, bind_ok]
  exact (put_takes (.start out) (by simpa [dataOctets] using room)).imp fun _ => Exists.imp fun _ => And.left

theorem write_ns_takes (nm : names.Name) : Takes (responder.data.write_data (.Ns nm)) (dataOctets (.Ns nm)) := fun out room => by
  unfold responder.data.write_data
  simp only [name_bytes_eq, bind_ok]
  exact (put_takes (.start out) (by simpa [dataOctets] using room)).imp fun _ => Exists.imp fun _ => And.left

theorem write_soa_takes (soa : records.Soa) : Takes (responder.data.write_soa soa) (soaOctets soa) := fun out room => by
  simp [soaOctets, Slice.length] at room
  obtain ⟨_, _, run1, one⟩ := put_takes (x := nameBytes soa.primary) (.start out) (by simp [Slice.length]; omega)
  obtain ⟨_, _, run2, two⟩ := put_takes (x := nameBytes soa.mailbox) one (by simp [Slice.length]; omega)
  obtain ⟨_, _, run3, three⟩ := put_takes (x := (core.num.U32.to_be_bytes soa.serial).to_slice) two (by simp [Slice.length]; omega)
  obtain ⟨_, _, run4, four⟩ := put_takes (x := (core.num.U32.to_be_bytes soa.refresh_s).to_slice) three (by simp [Slice.length]; omega)
  obtain ⟨_, _, run5, five⟩ := put_takes (x := (core.num.U32.to_be_bytes soa.retry_s).to_slice) four (by simp [Slice.length]; omega)
  obtain ⟨_, _, run6, six⟩ := put_takes (x := (core.num.U32.to_be_bytes soa.expire_s).to_slice) five (by simp [Slice.length]; omega)
  obtain ⟨n, out', run7, _⟩ := put_takes (x := (core.num.U32.to_be_bytes soa.minimum_s).to_slice) six (by simp [Slice.length]; omega)
  refine ⟨n, out', ?_⟩
  unfold responder.data.write_soa
  simp only [name_bytes_eq, lift, bind_ok, uncurry_apply_pair, branch_ok, run1, run2, run3, run4, run5, run6, run7]

theorem data_kind_ok (d : records.Data) : ∃ kind, d.kind = ok kind := by
  cases d <;> exact ⟨_, rfl⟩

theorem a_kind (address : core.net.ip_addr.Ipv4Addr) : (records.Data.A address).kind = ok responder.store.A := by
  unfold records.Data.kind records.RecordType.A responder.store.A; rfl

theorem ns_kind (nm : names.Name) : (records.Data.Ns nm).kind = ok responder.store.NS := by
  unfold records.Data.kind records.RecordType.NS responder.store.NS; rfl

end DnsEffect.Responder.Store
