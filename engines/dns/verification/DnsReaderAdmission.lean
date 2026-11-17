import DnsCapacity
import DnsDelivery

namespace DnsEngine.Interface

theorem readFrame_body_bound {stream body rest : Dns.Bytes}
    (h : Dns.Interface.readFrame stream = some (body,rest)) : body.length ≤ 65535 := by
  unfold Dns.Interface.readFrame at h
  split at h
  · cases h
    have hb := be16_le stream 0
    simp only [Dns.slice, List.length_take] at ⊢
    omega
  · cases h

theorem delivers_tcp_admitted {cfg : Config} {s : State} {key : Nat} {body : Dns.Bytes} {i : Input}
    (hroom : ServerRoom cfg s) (hbound : body.length ≤ 65535) (hd : Delivers (.tcp key) body i) :
    InputBelow cfg s i := by
  cases i with
  | message route m size =>
    obtain ⟨rfl,hdecoded,rfl⟩ := hd
    exact ⟨hroom,body,rfl,hbound,hdecoded⟩
  | malformed route f =>
    obtain ⟨rfl,herror,hrecovers⟩ := hd
    exact ⟨hroom,body,hbound,herror,hrecovers⟩
  | _ => cases hd

theorem Obligations.read_available_admitted {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) (cfg : Config) (s : State) (key : Nat) (bytes : Dns.Bytes)
    {i : Input} (hi : i ∈ (host.readAvailable cfg s key bytes).1) : InputBelow cfg s i := by
  have hroom := h.read_reserves key bytes hi
  have hr := h.read key (readSlots cfg s) bytes
  change i ∈ (host.read key (readSlots cfg s) bytes).1 at hi
  unfold StreamDelivers at hr
  split at hr
  · rw [hr.1] at hi
    cases hi
  · cases hframe : Dns.Interface.readFrame bytes with
    | some pair =>
      obtain ⟨body,rest⟩ := pair
      rw [hframe] at hr
      obtain ⟨⟨j,hdelivers,hinputs⟩,_⟩ := hr
      rw [hinputs] at hi
      have hij := List.mem_singleton.mp hi
      subst i
      exact delivers_tcp_admitted hroom (readFrame_body_bound hframe) hdelivers
    | none =>
      rw [hframe] at hr
      rw [hr.1] at hi
      split at hi
      · cases hi
      · have hij := List.mem_singleton.mp hi
        subst i
        trivial

#print axioms readFrame_body_bound
#print axioms delivers_tcp_admitted
#print axioms Obligations.read_available_admitted

end DnsEngine.Interface
