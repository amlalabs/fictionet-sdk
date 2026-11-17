import LinkNdFixed
import LinkNdReceiverDerived
import LinkNdHeaderFacts

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkNdHeader

def roleView : Link.Nd.Role → ndp.Role
  | .host => .Host
  | .router => .Router

def roleEq : ndp.Role → ndp.Role → Bool
  | .Host, .Host | .Router, .Router => true
  | _, _ => false

/-- Contracts for the receiver methods supplied by the trusted adapter. -/
structure ReceiverCalls {R : Type} (inst : ndp.ReceiverView R) (receiver : R)
    (rx : Link.Nd.Receiver) : Prop where
  role : inst.role receiver = ok (roleView rx.role)
  valid : ∀ target, inst.valid receiver target = ok (rx.valid (LinkWire.ip6 target.val))
  proxied : ∀ target, inst.proxied receiver target = ok (rx.proxied (LinkWire.ip6 target.val))
  tentative : ∀ target,
    inst.tentative receiver target = ok (rx.tentative (LinkWire.ip6 target.val))
  firstHop : ∀ destination, ∃ hop, inst.first_hop receiver destination = ok hop ∧
    hop.map (fun x => LinkWire.ip6 x.val) = rx.firstHop (LinkWire.ip6 destination.val)

def accept {R : Type} (s : ndp.Message R) (f : ndp.fixed.Fixed) (header : ndp.Header) :
    core.result.Result Unit ndp.Error × ndp.Message R :=
  (.Ok (), { s with
      header := header, fixed := f, header_done := true,
      out := some (.Ok (.More (.Header header))) })

def headerResult {R : Type} (rx : Link.Nd.Receiver) (s : ndp.Message R)
    (f : ndp.fixed.Fixed) : core.result.Result (Option ndp.Header) ndp.Error →
      core.result.Result Unit ndp.Error × ndp.Message R
  | .Err error => (.Err error, { s with fixed := f })
  | .Ok none => (.Ok (), { s with fixed := f })
  | .Ok (some header) => match LinkNdValidate.addressResult header s.envelope with
    | .Err error => (.Err error, { s with fixed := f })
    | .Ok _ => match s.receiver with
      | none => accept s f header
      | some _ => if LinkNdHeaderFacts.allowed rx (LinkWire.ip6 s.envelope.source.val)
          (LinkNdValidate.bodyView header) then accept s f header
        else (.Err .Receiver, { s with fixed := f })

theorem role_eq_value (a b : ndp.Role) :
    ndp.Role.Insts.CoreCmpPartialEqRole.eq a b = ok (roleEq a b) := by
  obtain ⟨value, call, valid⟩ := LinkNdDerived.role_eq a b
  cases a <;> cases b <;> simp_all [roleEq]

theorem hop_matches (a b : U128) :
    LinkWire.ip6 a.val = LinkWire.ip6 b.val ↔ a = b := by
  rw [LinkWire.ip6_injective (by scalar_tac) (by scalar_tac)]
  exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩

theorem header_byte_step {R : Type} (inst : ndp.ReceiverView R)
    (rx : Link.Nd.Receiver) (s : ndp.Message R) (byte : U8)
    (result : core.result.Result (Option ndp.Header) ndp.Error) (f : ndp.fixed.Fixed)
    (fixed : ndp.fixed.Fixed.byte s.fixed byte = ok (result, f))
    (receiver : ∀ value, s.receiver = some value → ReceiverCalls inst value rx) :
    ndp.Message.header_byte inst s byte = ok (headerResult rx s f result) := by
  unfold ndp.Message.header_byte
  rw [fixed, bind_ok]
  simp only [uncurry_apply_pair]
  cases result with
  | Err error => simp only [Library.result_branch_err, bind_ok,
      Library.result_residual_same, headerResult]
  | Ok value =>
    simp only [Library.result_branch_ok, bind_ok]
    cases value with
    | none => rfl
    | some header =>
      dsimp only
      rw [LinkNdValidate.validate_header_total]
      simp only [bind_ok]
      cases address : LinkNdValidate.addressResult header s.envelope with
      | Err error => simp only [Library.result_branch_err, bind_ok,
          Library.result_residual_same, headerResult, address]
      | Ok marker =>
        cases marker
        simp only [Library.result_branch_ok, bind_ok]
        cases hr : s.receiver with
        | none => simp only [headerResult, address, hr, accept]
        | some value =>
          have calls := receiver value hr
          cases header with
          | RouterSolicitation =>
            simp only [calls.role, bind_ok, role_eq_value, headerResult, address, hr,
              LinkNdValidate.bodyView, LinkNdHeaderFacts.allowed, accept]
            cases rx.role <;> rfl
          | RouterAdvertisement hop managed other lifetime reachable retrans =>
            simp only [headerResult, address, hr, LinkNdValidate.bodyView,
              LinkNdHeaderFacts.allowed, ↓reduceIte, accept]
          | NeighborSolicitation target =>
            simp only [calls.valid, calls.proxied, calls.tentative, bind_ok,
              headerResult, address, hr, LinkNdValidate.bodyView, LinkNdHeaderFacts.allowed, accept]
            split <;> rfl
          | NeighborAdvertisement router solicited overrides target =>
            simp only [headerResult, address, hr, LinkNdValidate.bodyView,
              LinkNdHeaderFacts.allowed, ↓reduceIte, accept]
          | Redirect target destination =>
            obtain ⟨hop, hop_call, hop_value⟩ := calls.firstHop destination
            simp only [calls.role, bind_ok, role_eq_value, headerResult, address, hr,
              LinkNdValidate.bodyView, LinkNdHeaderFacts.allowed, accept]
            cases role : rx.role with
            | router => rfl
            | host =>
              simp only [roleView, roleEq, Bool.false_eq_true, ↓reduceIte,
                hop_call, bind_ok, ← hop_value]
              cases hop with
              | none => rfl
              | some previous =>
                have matchHop : (some (LinkWire.ip6 previous.val) ==
                    some (LinkWire.ip6 s.envelope.source.val)) =
                    decide (previous = s.envelope.source) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [beq_iff_eq, Option.some.injEq, hop_matches, decide_eq_true_eq]
                simp only [Option.map_some, matchHop]
                by_cases same : previous = s.envelope.source <;> simp [same]

theorem header_byte_valid {R : Type} (inst : ndp.ReceiverView R)
    (rx : Link.Nd.Receiver) (s : ndp.Message R) (byte : U8)
    (header : ndp.Header) (f : ndp.fixed.Fixed) (ip : Link.Nd.IpFields)
    (bytes : Link.Bytes) (message : Link.Nd.Message)
    (fixed : ndp.fixed.Fixed.byte s.fixed byte = ok (.Ok (some header), f))
    (receiver : ∀ value, s.receiver = some value → ReceiverCalls inst value rx)
    (source : ip.src = LinkWire.ip6 s.envelope.source.val)
    (body : LinkNdValidate.bodyView header = message.body)
    (address : LinkNdAddressFacts.AddressValid (LinkNdValidate.bodyView header)
      (LinkWire.ip6 s.envelope.source.val) (LinkWire.ip6 s.envelope.destination.val))
    (valid : Link.Nd.Valid rx ip bytes message) :
    ndp.Message.header_byte inst s byte = ok (accept s f header) := by
  have allowed := LinkNdHeaderFacts.valid_allowed rx ip bytes message valid
  rw [source, ← body] at allowed
  have addresses := (LinkNdValidate.validate_header_accepts header s.envelope).mpr address
  rw [LinkNdValidate.validate_header_total] at addresses
  have addressResult : LinkNdValidate.addressResult header s.envelope = .Ok () := by
    simpa only [ok.injEq] using addresses
  rw [header_byte_step inst rx s byte (.Ok (some header)) f fixed receiver]
  simp only [headerResult, addressResult]
  cases s.receiver <;> simp only [allowed, ↓reduceIte]

theorem host_rs_rejected {R : Type} (inst : ndp.ReceiverView R)
    (rx : Link.Nd.Receiver) (s : ndp.Message R) (byte : U8)
    (f : ndp.fixed.Fixed) (value : R)
    (fixed : ndp.fixed.Fixed.byte s.fixed byte = ok (.Ok (some .RouterSolicitation), f))
    (receiver : s.receiver = some value) (calls : ReceiverCalls inst value rx)
    (host : rx.role = .host) :
    ndp.Message.header_byte inst s byte = ok (.Err .Receiver, { s with fixed := f }) := by
  have allCalls : ∀ other, s.receiver = some other → ReceiverCalls inst other rx := by
    intro other same
    have : value = other := Option.some.inj (receiver.symm.trans same)
    exact this ▸ calls
  rw [header_byte_step inst rx s byte (.Ok (some .RouterSolicitation)) f fixed allCalls]
  simp [headerResult, LinkNdValidate.addressResult, receiver, LinkNdValidate.bodyView,
    LinkNdHeaderFacts.allowed, host]

#print axioms header_byte_step
#print axioms header_byte_valid
#print axioms host_rs_rejected

end LinkNdHeader
