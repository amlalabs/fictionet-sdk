module

public import CryptoSpec.Ed25519
public import Jose.Spec.ProtoSpec

section

@[expose] public section

open Aeneas.Std Wire
namespace JoseProtoSpec
namespace Rfc3986
end Rfc3986
theorem claims_valid_zero_leeway (valid : ClaimsValid uri3986 recipient now claims) :
    ClaimsValidWithLeeway uri3986 recipient now 0 0 claims := by
  obtain ⟨issuer, subject, audience, expiration, notBefore⟩ := valid
  exact ⟨issuer, subject, audience, le_rfl, le_rfl, by simpa using expiration, by simpa using notBefore⟩

end JoseProtoSpec

end
