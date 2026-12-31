import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Form.AdmissionView

/-! # A host that talks to itself over IPv4

What `v4::Host::addressed4` answers for a datagram from the host's one address to that address, when the
host takes datagrams from its own addresses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerV4

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem addressed4_to_itself {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {addresses : Slice Cidr4} {own : Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (one : host.v4_len = 1#usize) (first : addresses.val[0]? = some own) (alone : own.«prefix» = 32#u8)
    (unicast : unicastSource4 own.address = true) (loopback : host.config.loopback = true) :
    v4.Host.addressed4 mem host own.address own.address .Unicast = ok .Ours := by
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨⟨notZero, notLoop⟩, low⟩, notLinkLocal⟩ := unicast
  have entry : Slice.index_usize addresses 0#usize = ok own := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
    rw [show addresses.val[(0#usize : Usize).val]? = some own from first]
  have allowed : v4.source_allowed_by_prefix4 own own.address true = ok true := by
    obtain ⟨_, run, rfl⟩ := Library.ok_of_spec (source_allowed_by_prefix4_spec own own.address true)
    simpa [PrefixRejects4, alone] using run
  obtain ⟨high, shiftHigh, highIs, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec own.address 28#i32 (by decide) (by decide))
  obtain ⟨top, shiftTop, topIs, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec own.address 24#i32 (by decide) (by decide))
  simp only [Nat.shiftRight_eq_div_pow] at highIs topIs
  have group : high ≠ 14#u32 := fun is => by rw [is] at highIs; simp at highIs; omega
  have loop : top ≠ 127#u32 := fun is => by rw [is] at topIs; simp at topIs; omega
  have wide : ¬ IpEffect.BroadcastEverywhere4 own.address := by rintro (all | linkLocal) <;> omega
  have all : own.address ≠ core.num.U32.MAX := fun is => wide (.inl (by rw [is]; decide))
  have none_ : own.address ≠ 0#u32 := fun is => notZero (by rw [is]; rfl)
  have hosts : own.address ≠ 3758096385#u32 := fun is => by rw [is] at low; simp at low
  have next : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    obtain ⟨one_, run, is⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [run, show one_ = 1#usize from UScalar.eq_of_val_eq (by simpa using is)]
  unfold v4.Host.addressed4 v4.Host.addressed4_from
  simp only [shiftHigh, shiftTop, IpEffect.broadcast_everywhere4_run, group, wide, loop, all, none_, hosts, read, one, loopback,
    bind_ok, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [v4.Host.addressed4_from_loop.eq_def]
  simp only [entry, allowed, v4.classify4, next, bind_ok, ↓reduceIte, show (0#usize : Usize) < 1#usize by decide]
  rw [v4.Host.addressed4_from_loop.eq_def]
  simp

end IpLayerTop
