import FictionetProtoLink
import Library
import CodecMeaning.Equality

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkNdDerived

theorem envelope_clone (x : ndp.Envelope) :
    ndp.Envelope.Insts.CoreCloneClone.clone x = ok x := rfl

theorem header_clone (x : ndp.Header) :
    ndp.Header.Insts.CoreCloneClone.clone x = ok x := rfl

theorem prefix_clone (x : ndp.PrefixInformation) :
    ndp.PrefixInformation.Insts.CoreCloneClone.clone x = ok x := rfl

theorem option_clone (x : ndp.NdOption) :
    ndp.NdOption.Insts.CoreCloneClone.clone x = ok x := rfl

theorem event_clone (x : ndp.Event) :
    ndp.Event.Insts.CoreCloneClone.clone x = ok x := rfl

theorem error_clone (x : ndp.Error) :
    ndp.Error.Insts.CoreCloneClone.clone x = ok x := by cases x <;> rfl

theorem header_assert_fields (x : ndp.Header) :
    ndp.Header.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem prefix_assert_fields (x : ndp.PrefixInformation) :
    ndp.PrefixInformation.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem option_assert_fields (x : ndp.NdOption) :
    ndp.NdOption.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem event_assert_fields (x : ndp.Event) :
    ndp.Event.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

def Decides (result : Result Bool) (p : Prop) : Prop :=
  ∃ same, result = ok same ∧ (same = true ↔ p)

theorem error_eq (a b : ndp.Error) :
    Decides (ndp.Error.Insts.CoreCmpPartialEqError.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, ndp.Error.Insts.CoreCmpPartialEqError.eq, ndp.Error.read_discriminant]

theorem prefix_eq (a b : ndp.PrefixInformation) :
    Decides (ndp.PrefixInformation.Insts.CoreCmpPartialEqPrefixInformation.eq a b)
      (a = b) := by
  cases a
  cases b
  simp only [Decides, ndp.PrefixInformation.Insts.CoreCmpPartialEqPrefixInformation.eq,
    ndp.PrefixInformation.mk.injEq]
  split_ifs <;> exact ⟨_, rfl, by simp_all⟩

theorem header_eq (a b : ndp.Header) :
    Decides (ndp.Header.Insts.CoreCmpPartialEqHeader.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp only [Decides, ndp.Header.Insts.CoreCmpPartialEqHeader.eq,
      ndp.Header.read_discriminant, CodecMeaning.bool_eq, lift, bind_ok]
  all_goals split_ifs <;> simp_all

theorem option_eq (a b : ndp.NdOption) :
    Decides (ndp.NdOption.Insts.CoreCmpPartialEqNdOption.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp only [ndp.NdOption.Insts.CoreCmpPartialEqNdOption.eq,
      ndp.NdOption.read_discriminant, lift, bind_ok]
  all_goals try first
    | solve | simp [Decides]
    | simpa [Decides] using CodecMeaning.byte_array_eq _ _
    | simpa [Decides] using CodecMeaning.span_eq _ _
    | simpa [Decides] using prefix_eq _ _
  rename_i kind span kind' span'
  obtain ⟨same, heq, hsame⟩ := CodecMeaning.span_eq span span'
  by_cases hk : kind = kind' <;> cases same <;> simp_all [Decides]

theorem event_eq (a b : ndp.Event) :
    Decides (ndp.Event.Insts.CoreCmpPartialEqEvent.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp only [ndp.Event.Insts.CoreCmpPartialEqEvent.eq, ndp.Event.read_discriminant]
  all_goals first
    | solve | simp [Decides]
    | simpa [Decides] using header_eq _ _
    | simpa [Decides] using option_eq _ _

theorem solicitation_clone (x : ndp.fixed.Solicitation) :
    ndp.fixed.Solicitation.Insts.CoreCloneClone.clone x = ok x := rfl
theorem solicitation_assert_fields (x : ndp.fixed.Solicitation) :
    ndp.fixed.Solicitation.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem advertisement_clone (x : ndp.fixed.Advertisement) :
    ndp.fixed.Advertisement.Insts.CoreCloneClone.clone x = ok x := rfl
theorem advertisement_assert_fields (x : ndp.fixed.Advertisement) :
    ndp.fixed.Advertisement.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem neighbor_clone (x : ndp.fixed.Neighbor) :
    ndp.fixed.Neighbor.Insts.CoreCloneClone.clone x = ok x := rfl
theorem neighbor_assert_fields (x : ndp.fixed.Neighbor) :
    ndp.fixed.Neighbor.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem redirect_clone (x : ndp.fixed.Redirect) :
    ndp.fixed.Redirect.Insts.CoreCloneClone.clone x = ok x := rfl
theorem redirect_assert_fields (x : ndp.fixed.Redirect) :
    ndp.fixed.Redirect.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

theorem u16_eq (a b : fictionet_pz.byteorder.U16) :
    Decides (fictionet_pz.byteorder.U16.Insts.CoreCmpPartialEqU16.eq a b) (a = b) :=
  CodecMeaning.byte_array_eq a b

theorem u32_eq (a b : fictionet_pz.byteorder.U32) :
    Decides (fictionet_pz.byteorder.U32.Insts.CoreCmpPartialEqU32.eq a b) (a = b) :=
  CodecMeaning.byte_array_eq a b

theorem solicitation_eq (a b : ndp.fixed.Solicitation) :
    Decides (ndp.fixed.Solicitation.Insts.CoreCmpPartialEqSolicitation.eq a b) (a = b) := by
  obtain ⟨c, hc, hcv⟩ := u16_eq a.checksum b.checksum
  obtain ⟨r, hr, hrv⟩ := u32_eq a.reserved b.reserved
  cases a
  cases b
  simp only [Decides, ndp.fixed.Solicitation.Insts.CoreCmpPartialEqSolicitation.eq, hc, hr,
    bind_ok]
  split_ifs <;> cases c <;> cases r <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [ndp.fixed.Solicitation.mk.injEq] <;>
    (try simp only [true_iff, false_iff, Bool.false_eq_true] at *) <;> tauto

theorem advertisement_eq (a b : ndp.fixed.Advertisement) :
    Decides (ndp.fixed.Advertisement.Insts.CoreCmpPartialEqAdvertisement.eq a b) (a = b) := by
  obtain ⟨c, hc, hcv⟩ := u16_eq a.checksum b.checksum
  obtain ⟨l, hl, hlv⟩ := u16_eq a.lifetime b.lifetime
  obtain ⟨r, hr, hrv⟩ := u32_eq a.reachable b.reachable
  obtain ⟨t, ht, htv⟩ := u32_eq a.retrans b.retrans
  cases a
  cases b
  simp only [Decides, ndp.fixed.Advertisement.Insts.CoreCmpPartialEqAdvertisement.eq, hc, hl, hr,
    ht, bind_ok]
  split_ifs <;> cases c <;> cases l <;> cases r <;> cases t <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [ndp.fixed.Advertisement.mk.injEq] <;>
    (try simp only [true_iff, false_iff, Bool.false_eq_true] at *) <;> tauto

theorem neighbor_eq (a b : ndp.fixed.Neighbor) :
    Decides (ndp.fixed.Neighbor.Insts.CoreCmpPartialEqNeighbor.eq a b) (a = b) := by
  obtain ⟨c, hc, hcv⟩ := u16_eq a.checksum b.checksum
  obtain ⟨f, hf, hfv⟩ := u32_eq a.flags b.flags
  obtain ⟨same, heq, hsame⟩ := CodecMeaning.byte_array_eq a.target b.target
  cases a
  cases b
  simp only [Decides, ndp.fixed.Neighbor.Insts.CoreCmpPartialEqNeighbor.eq, hc, hf, heq, bind_ok]
  split_ifs <;> cases c <;> cases f <;> cases same <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [ndp.fixed.Neighbor.mk.injEq] <;>
    (try simp only [true_iff, false_iff, Bool.false_eq_true] at *) <;> tauto

theorem redirect_eq (a b : ndp.fixed.Redirect) :
    Decides (ndp.fixed.Redirect.Insts.CoreCmpPartialEqRedirect.eq a b) (a = b) := by
  obtain ⟨c, hc, hcv⟩ := u16_eq a.checksum b.checksum
  obtain ⟨r, hr, hrv⟩ := u32_eq a.reserved b.reserved
  obtain ⟨target, ht, htarget⟩ := CodecMeaning.byte_array_eq a.target b.target
  obtain ⟨destination, hd, hdest⟩ := CodecMeaning.byte_array_eq a.destination b.destination
  cases a
  cases b
  simp only [Decides, ndp.fixed.Redirect.Insts.CoreCmpPartialEqRedirect.eq, hc, hr, ht, hd,
    bind_ok]
  split_ifs <;> cases c <;> cases r <;> cases target <;> cases destination <;>
    refine ⟨_, rfl, ?_⟩ <;> simp only [ndp.fixed.Redirect.mk.injEq] <;>
    (try simp only [true_iff, false_iff, Bool.false_eq_true] at *) <;> tauto

#print axioms error_eq
#print axioms prefix_eq
#print axioms header_eq
#print axioms option_eq
#print axioms event_eq
#print axioms solicitation_eq
#print axioms advertisement_eq
#print axioms neighbor_eq
#print axioms redirect_eq

end LinkNdDerived
