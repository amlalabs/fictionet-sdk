import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::net_of`, the one place proofs read it

`net_of request interface`: the address that names the client's subnet
(RFC 2131 section 4.3.1): 'ciaddr' of a DHCPINFORM that carries one; else
'giaddr' when a relay set it; else 'ciaddr' when set; else the address of
the interface the message came in on.

Form: branching (four outcomes). `NetOfRun` has one constructor per
outcome and `net_of_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DhcpServerRecv

/-- A run of `net_of`, one constructor per outcome. -/
inductive NetOfRun (r : server.request.Request) (iface : U32) : U32 → Prop
  /-- A DHCPINFORM with 'ciaddr' set: 'ciaddr'. -/
  | inform (kind : r.kind = .Inform) (ciaddr : r.header.ciaddr ≠ 0#u32) :
      NetOfRun r iface r.header.ciaddr
  /-- Otherwise, through a relay: 'giaddr'. -/
  | relayed (notInform : ¬ (r.kind = .Inform ∧ r.header.ciaddr ≠ 0#u32))
      (giaddr : r.header.giaddr ≠ 0#u32) :
      NetOfRun r iface r.header.giaddr
  /-- Otherwise, with 'ciaddr' set: 'ciaddr'. -/
  | renewing (notInform : ¬ (r.kind = .Inform ∧ r.header.ciaddr ≠ 0#u32))
      (giaddr : r.header.giaddr = 0#u32) (ciaddr : r.header.ciaddr ≠ 0#u32) :
      NetOfRun r iface r.header.ciaddr
  /-- Neither set: the interface's address. -/
  | direct (giaddr : r.header.giaddr = 0#u32) (ciaddr : r.header.ciaddr = 0#u32) :
      NetOfRun r iface iface

/-- The effect lemma of `receive::net_of`. -/
theorem net_of_effect (r : server.request.Request) (iface res : U32) :
    server.receive.net_of r iface = ok res ↔ NetOfRun r iface res := by
  unfold server.receive.net_of
  constructor
  · intro h
    by_cases hc : r.header.ciaddr = 0#u32
    · by_cases hg : r.header.giaddr = 0#u32
      · have h' : iface = res := by cases hk : r.kind <;> simpa [hk, hc, hg] using h
        subst h'
        exact .direct hg hc
      · have h' : r.header.giaddr = res := by cases hk : r.kind <;> simpa [hk, hc, hg] using h
        subst h'
        exact .relayed (fun h' => h'.2 hc) hg
    · by_cases hi : r.kind = .Inform
      · have h' : r.header.ciaddr = res := by simpa [hi, hc] using h
        subst h'
        exact .inform hi hc
      · by_cases hg : r.header.giaddr = 0#u32
        · have h' : r.header.ciaddr = res := by
            cases hk : r.kind <;> simp_all
          subst h'
          exact .renewing (fun h' => hi h'.1) hg hc
        · have h' : r.header.giaddr = res := by
            cases hk : r.kind <;> simp_all
          subst h'
          exact .relayed (fun h' => hi h'.1) hg
  · intro hr
    cases hr with
    | inform hi hc => simp [hi, hc]
    | relayed hn hg => cases hk : r.kind <;> simp_all
    | renewing hn hg hc => cases hk : r.kind <;> simp_all
    | direct hg hc => cases hk : r.kind <;> simp [hk, hc, hg]

end DhcpServerRecv
