import Ip.Spec.HostRules

/-!
# Addresses IP gives the link (RFC 4862 5.4, 5.4.5)

IP holds the host's IPv6 address list. It passes each new address down to the
link (`StackBoundary.AddressRequest.install`) and each address it gives up
(`withdraw`); the link tests a new address and reports it assigned or a
duplicate (`StackBoundary.AddressReport`).

RFC 4862 5.4, verbatim:

   An address on which the Duplicate Address Detection procedure is
   applied is said to be tentative until the procedure has completed
   successfully.  A tentative address is not considered "assigned to an
   interface" in the traditional sense.

RFC 4862 5.4, verbatim:

   It should also be noted that Duplicate Address Detection must be
   performed prior to assigning an address to an interface in order to
   prevent multiple nodes from using the same address simultaneously.
   If a node begins using an address in parallel with Duplicate Address
   Detection, and another node is already using the address, the node
   performing Duplicate Address Detection will erroneously process
   traffic intended for the other node, resulting in such possible
   negative consequences as the resetting of open TCP connections.

RFC 4862 5.4.5, verbatim:

   A tentative address that is determined to be a duplicate as described
   above MUST NOT be assigned to an interface, and the node SHOULD log a
   system management error.
-/

namespace FictionetSpec.Ip.Host


/-- One crossing of the host's IPv6 address list between IP and the link: a
request IP passes down, or a report the link passes up. -/
inductive AddressEvent where
  | request (r : StackBoundary.AddressRequest)
  | report (r : StackBoundary.AddressReport)

/-- After the crossings `h`, oldest first, address `a` is assigned: the link
reported it assigned after IP last installed it, and since that install IP has
not withdrawn it, nor installed it again, nor has the link reported it a
duplicate or invalid ("invalid address - an address that is not assigned to
any interface", RFC 4862 2). -/
def AssignedAfter (h : List AddressEvent) (a : List UInt8) : Prop :=
  ∃ pre mid post anycast preferred valid,
    h = pre ++ [.request (.install a anycast preferred valid)] ++ mid ++
      [.report (.assigned a)] ++ post ∧
    (∀ any p v, AddressEvent.request (.install a any p v) ∉ mid ++ post) ∧
    AddressEvent.request (.withdraw a) ∉ mid ++ post ∧
    (∀ disabled, AddressEvent.report (.duplicate a disabled) ∉ mid ++ post) ∧
    AddressEvent.report (.invalid a) ∉ mid ++ post

/-- IP treats an IPv6 address as its own only after the link reports it
assigned: every address of `cfg.own6` is assigned after the crossings `h`. A
tentative address is not "assigned to an interface" (RFC 4862 5.4), and a
duplicate "MUST NOT be assigned to an interface" (RFC 4862 5.4.5). -/
def OwnOnlyAssigned (cfg : HostConfig) (h : List AddressEvent) : Prop :=
  ∀ a, cfg.own6 a = true → AssignedAfter h a

end FictionetSpec.Ip.Host
