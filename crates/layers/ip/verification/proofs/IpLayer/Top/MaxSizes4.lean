import DatagramsInterface.Effect.Length
import FictionetLayerIp.Groups.Ip_max_sizes4
import IpLayer.Effect.Constants
import IpLayer.Effect.PayloadMax4
import Library

/-! # `Ip::max_sizes4`: the sizes for an IPv4 destination -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv4 receive limit is the data one reassembly slot holds, or the payload the link carries whole
when that is more, at most 65,515 octets. The send limit is that payload, or less where the path of the
destination has a smaller MTU on record. -/
theorem max_sizes4_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (query : U32 × U32 × U8) (entries : Slice PathMtu4)
    (view : Pmtu4View mem s.host entries) :
    let entry := pathSlot4 entries s.host.path_mtu_entries.1.val query.2.1
    ∃ sizes : U32 × U32, Ip.max_sizes4 mem s now query = ok sizes ∧
      sizes.1.val = min (max s.reasm.data_max.val s.host.payload_max.1.val) 65515 ∧
      sizes.2.val = if holds4 entry query.2.1 s.host.now s.host.config.path_mtu_expiry_ms.1
        then min s.host.payload_max.1.val (entry.mtu.val - 20)
        else s.host.payload_max.1.val := by
  rcases query with ⟨_, destination, _⟩
  obtain ⟨send, sends, limit⟩ := payload_max4_native mem s.host entries view destination
  obtain ⟨reassembly, readData, data⟩ := DatagramsEffect.length_val s.reasm.data_max
  obtain ⟨most, less, is⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := LENGTH_MAX) (y := v4.HEADER) (by rw [IpEffect.LENGTH_MAX_eq, IpEffect.v4_HEADER_eq]; decide))
  have is : most.val = 65515 := by simpa [IpEffect.LENGTH_MAX_eq, IpEffect.v4_HEADER_eq] using is
  have value : (UScalar.cast .U32 most : U32).val = 65515 :=
    (UScalar.cast_val_eq ..).trans (by rw [is]; decide)
  rcases payload : s.host.payload_max with ⟨link, other⟩
  unfold Ip.max_sizes4
  rw [payload]
  simp only [Std.uncurry_apply_pair, readData, less, bind_ok, lift, sends]
  generalize (UScalar.cast .U32 most : U32) = cap at value
  split <;> simp only [bind_ok] <;> split <;> simp only [bind_ok] <;>
    exact ⟨_, rfl, by scalar_tac, by rw [limit, payload]⟩

end IpLayerPmtu
