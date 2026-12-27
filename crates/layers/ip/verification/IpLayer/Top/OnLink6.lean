import IpLayer.Top.Form.State

/-! # The networks of configured IPv6 addresses -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- A destination on a configured IPv6 prefix is on the link regardless of the address's assignment. -/
theorem onLinkTo6_of_configured {c : Config} {st : IpEvolvedState}
    {destination : List UInt8} {cidr : List UInt8 × Nat}
    (configured : cidr ∈ st.q.six.configured.map (·.cidr))
    (same : onPrefix6 destination cidr = true) :
    onLinkTo6 (st.hostConfig c) destination = true := by
  obtain ⟨entry, there, rfl⟩ := List.mem_map.mp configured
  have listed : st.q.six.configured.any (fun e => onPrefix6 destination e.cidr) = true :=
    List.any_eq_true.mpr ⟨entry, there, same⟩
  simp only [onLinkTo6, IpEvolvedState.hostConfig, Whole.Hosts.now, listed, Bool.or_true, Bool.true_or]

end IpLayerTop
