import Link.Facts.Core

namespace LinkNdHeaderFacts

/-- The receiver-dependent fixed-header checks in RFC 4861 sections
6.2.6, 7.2.3, and 8.1. Routers may discard Redirects privately. -/
def allowed (rx : Link.Nd.Receiver) (source : Link.Nd.Ip6) : Link.Nd.Body → Bool
  | .rs => rx.role == .router
  | .ns target => (rx.valid target || rx.proxied target) || rx.tentative target
  | .redirect _ destination => rx.role == .host && rx.firstHop destination == some source
  | _ => true

theorem valid_allowed (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields)
    (bytes : Link.Bytes) (message : Link.Nd.Message) (valid : Link.Nd.Valid rx ip bytes message) :
    allowed rx ip.src message.body = true := by
  obtain ⟨_, kind, _, broken, redirect, decoded⟩ := valid
  unfold Link.Nd.decodeFields at decoded
  split at decoded
  · cases decoded
  · rename_i full
    split at decoded
    · cases decoded
      have length : kind.fixedLen ≤ bytes.length := Nat.le_of_not_gt full
      cases kind with
      | routerSolicitation =>
        cases role : rx.role with
        | router => simp [allowed, Link.Nd.bodyOf, role]
        | host => simp [Link.Nd.broken, role] at broken
      | routerAdvertisement => rfl
      | neighborSolicitation =>
        simp [Link.Nd.broken, Nat.not_lt.mpr length, Link.Nd.bodyOf] at broken
        have last := broken.2
        simp [Link.Nd.brokenIf] at last
        by_cases valid : rx.valid (Link.Nd.ip6At bytes 8) = true <;>
          by_cases proxied : rx.proxied (Link.Nd.ip6At bytes 8) = true <;>
          simp_all [allowed, Link.Nd.bodyOf]
      | neighborAdvertisement => rfl
      | redirect =>
        have role := redirect rfl
        simp [Link.Nd.broken, role, Nat.not_lt.mpr length, Link.Nd.bodyOf] at broken
        have last := broken.2
        simpa [allowed, Link.Nd.bodyOf, role, Link.Nd.brokenIf] using last
    · cases decoded

#print axioms valid_allowed

end LinkNdHeaderFacts
