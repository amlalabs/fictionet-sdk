import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::Server::acknowledge`, the one place proofs read it

`acknowledge request pool key kind out`: a DHCPACK of the requested
address (`request_address`), its binding committed (RFC 2131 section 3.1
step 4). Nothing when the address may not be given (`binding_of`,
`grantable`), no lease can be given (`answered`, `ack_lease`), no row is
free (`slot`) or the DHCPACK is not encoded (`params_of`, `acked`). Else
the binding is written (`commit`), and the client's held offers let go
(`forget_offer`) unless the request answers one; a DHCPACK whose
parameters conflict with the offer it answers (`table::conflicts`) is a
DHCPNAK instead (`nak`).

Form: branching (eight outcomes). `AckRun` has one constructor per outcome
up to the row choice and `granted`, past it; `AckGrant` names the answers
`granted` reads, and `AckAfter` has one constructor per outcome after
`acked`. `acknowledge_effect` is the iff. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- The answers an acknowledgement of `a` reads before it encodes the
DHCPACK: the client's row `row`, the offer `offer` the request answers,
the lease and expiry, the row `sl` the binding takes, the parameters `prm`
of the client's row and the joined arena `j`. -/
structure AckGrant (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (a : U32) (row : Option Usize)
    (offer : Option server.Offer) (lease : Duration) (exp : Option U64) (sl : Usize)
    (prm : server.Params) (j : Slice U8) : Prop where
  address : server.request.Request.request_address r = ok (some a)
  binding : server.receive.Server.binding_of inst s pool key = ok row
  granted : server.receive.Server.grantable inst s pool key row a = ok true
  answered : server.acknowledge.Server.answered inst s pool key kind r.header.xid = ok offer
  leased : server.acknowledge.Server.ack_lease inst s r row offer a = ok (some (lease, exp))
  slotted : server.acknowledge.Server.slot inst s row = ok (some sl)
  params : server.receive.Server.params_of inst s row = ok prm
  joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok j

/-- What an acknowledgement of `a` does once `acked` answered `o3`, its
buffer `out1`: with no DHCPACK, nothing; else the binding (`exp`, row
`sl`) is committed (`commit`) and the client's held offers let go
(`forget_offer`) when the request answers no offer; or, when it answers
`o` and a parameter of the DHCPACK conflicts with it
(`table::conflicts`), the DHCPNAK `nak` gives, nothing committed. -/
inductive AckAfter (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key) (a : U32)
    (exp : Option U64) (sl : Usize) (out1 : Slice U8) :
    Option server.Offer → Option (Usize × server.Dest × server.Params) →
    Option server.Outcome × server.Server M B O D J × Slice U8 → Prop
  /-- The DHCPACK is not encoded: nothing, with what `acked` left in the
  buffer. -/
  | unencoded {offer : Option server.Offer} : AckAfter inst s r pool key a exp sl out1 offer none
      (none, s, out1)
  /-- No offer answered: the binding is committed and the client's held
  offers let go. -/
  | fresh {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {s1 s2 : server.Server M B O D J}
      (commit : server.acknowledge.Server.commit inst s sl
        { pool, key, address := a, expires_s := exp, state := .Live, params := recorded } =
        ok s1)
      (forget : server.acknowledge.Server.forget_offer inst s1 key = ok s2) :
      AckAfter inst s r pool key a exp sl out1 none (some (len, dest, recorded))
        (some (.Commit sl len dest), s2, out1)
  /-- An offer answered, a parameter in conflict with it: the DHCPNAK
  `nak` gives, nothing committed. -/
  | conflict {o : server.Offer} {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {oc : server.Outcome} {out2 : Slice U8}
      (conflicts : server.table.conflicts o.params recorded = ok true)
      (nak : server.acknowledge.Server.nak inst s r pool out1 = ok (oc, out2)) :
      AckAfter inst s r pool key a exp sl out1 (some o) (some (len, dest, recorded))
        (some oc, s, out2)
  /-- An offer answered, no parameter in conflict: the binding is
  committed, the offer kept. -/
  | answers {o : server.Offer} {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {s1 : server.Server M B O D J}
      (conflicts : server.table.conflicts o.params recorded = ok false)
      (commit : server.acknowledge.Server.commit inst s sl
        { pool, key, address := a, expires_s := exp, state := .Live, params := recorded } =
        ok s1) :
      AckAfter inst s r pool key a exp sl out1 (some o) (some (len, dest, recorded))
        (some (.Commit sl len dest), s1, out1)
/-- A run of `acknowledge`, one constructor per outcome. -/
inductive AckRun (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8) :
    Option server.Outcome × server.Server M B O D J × Slice U8 → Prop
  /-- No requested address: nothing. -/
  | no_address (address : server.request.Request.request_address r = ok none) :
      AckRun inst s r pool key kind out (none, s, out)
  /-- The address may not be given to the client: nothing. -/
  | refused {a : U32} {row : Option Usize}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.Server.binding_of inst s pool key = ok row)
      (granted : server.receive.Server.grantable inst s pool key row a = ok false) :
      AckRun inst s r pool key kind out (none, s, out)
  /-- No lease to give: nothing. -/
  | no_lease {a : U32} {row : Option Usize} {offer : Option server.Offer}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.Server.binding_of inst s pool key = ok row)
      (granted : server.receive.Server.grantable inst s pool key row a = ok true)
      (answered : server.acknowledge.Server.answered inst s pool key kind r.header.xid =
        ok offer)
      (leased : server.acknowledge.Server.ack_lease inst s r row offer a = ok none) :
      AckRun inst s r pool key kind out (none, s, out)
  /-- No row for the binding: nothing. -/
  | no_slot {a : U32} {row : Option Usize} {offer : Option server.Offer} {lease : Duration}
      {exp : Option U64}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.Server.binding_of inst s pool key = ok row)
      (granted : server.receive.Server.grantable inst s pool key row a = ok true)
      (answered : server.acknowledge.Server.answered inst s pool key kind r.header.xid =
        ok offer)
      (leased : server.acknowledge.Server.ack_lease inst s r row offer a =
        ok (some (lease, exp)))
      (slotted : server.acknowledge.Server.slot inst s row = ok none) :
      AckRun inst s r pool key kind out (none, s, out)
  /-- The answers up to the row are in (`AckGrant`) and `acked` answered:
  what follows is `AckAfter`. -/
  | granted {a : U32} {row : Option Usize} {offer : Option server.Offer} {lease : Duration}
      {exp : Option U64} {sl : Usize} {prm : server.Params} {j out1 : Slice U8}
      {o3 : Option (Usize × server.Dest × server.Params)}
      {res : Option server.Outcome × server.Server M B O D J × Slice U8}
      (grant : AckGrant inst s r pool key kind a row offer lease exp sl prm j)
      (acked : server.acknowledge.acked
        { config := s.config, pool, key, request := r, joined := j, binding := prm }
        a lease out = ok (o3, out1))
      (after : AckAfter inst s r pool key a exp sl out1 offer o3 res) :
      AckRun inst s r pool key kind out res

theorem acknowledge_to_run (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.Server M B O D J × Slice U8)
    (h : server.acknowledge.Server.acknowledge inst s r pool key kind out = ok res) :
    AckRun inst s r pool key kind out res := by
  unfold server.acknowledge.Server.acknowledge at h
  obtain ⟨oa, hoa, h⟩ := bind_ok_iff.1 h
  cases oa with
  | none => cases ok_inj h; exact .no_address hoa
  | some a =>
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
  obtain ⟨g, hg, h⟩ := bind_ok_iff.1 h
  cases g
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .refused hoa hrow hg
  simp only [uncurry_apply_pair, ↓reduceIte] at h
  obtain ⟨offer, hoff, h⟩ := bind_ok_iff.1 h
  obtain ⟨al, hal, h⟩ := bind_ok_iff.1 h
  cases al with
  | none => cases ok_inj h; exact .no_lease hoa hrow hg hoff hal
  | some l =>
  obtain ⟨lease, exp⟩ := l
  simp only [uncurry_apply_pair] at h
  obtain ⟨so, hso, h⟩ := bind_ok_iff.1 h
  cases so with
  | none => cases ok_inj h; exact .no_slot hoa hrow hg hoff hal hso
  | some sl =>
  simp only [uncurry_apply_pair] at h
  obtain ⟨prm, hprm, h⟩ := bind_ok_iff.1 h
  obtain ⟨j, hj, h⟩ := bind_ok_iff.1 h
  have grant : AckGrant inst s r pool key kind a row offer lease exp sl prm j :=
    ⟨hoa, hrow, hg, hoff, hal, hso, hprm, hj⟩
  obtain ⟨⟨o3, out1⟩, hk, h⟩ := bind_ok_iff.1 h
  refine .granted grant hk ?_
  cases o3 with
  | none => cases ok_inj h; exact .unencoded
  | some x =>
  obtain ⟨len, dest, recorded⟩ := x
  simp only [uncurry_apply_pair] at h
  cases offer with
  | none =>
    obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
    obtain ⟨s2, hs2, h⟩ := bind_ok_iff.1 h
    cases ok_inj h
    exact .fresh hs1 hs2
  | some o =>
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.1 h
    cases cf
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .answers hcf hs1
    · simp only [uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨⟨oc, out2⟩, hn, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .conflict hcf hn

theorem acknowledge_of_run (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.Server M B O D J × Slice U8)
    (hr : AckRun inst s r pool key kind out res) :
    server.acknowledge.Server.acknowledge inst s r pool key kind out = ok res := by
  unfold server.acknowledge.Server.acknowledge
  cases hr with
  | no_address hoa => simp only [uncurry_apply_pair, hoa, bind_ok]
  | refused hoa hrow hg =>
    simp only [uncurry_apply_pair, hoa, bind_ok, hrow, hg, Bool.false_eq_true, ↓reduceIte]
  | no_lease hoa hrow hg hoff hal =>
    simp only [uncurry_apply_pair, hoa, bind_ok, hrow, hg, ↓reduceIte, hoff, hal]
  | no_slot hoa hrow hg hoff hal hso =>
    simp only [uncurry_apply_pair, hoa, bind_ok, hrow, hg, ↓reduceIte, hoff, hal, hso]
  | granted g hk ht =>
    simp only [uncurry_apply_pair, g.address, bind_ok, g.binding, g.granted, ↓reduceIte,
      g.answered, g.leased, g.slotted, g.params, g.joined]
    rw [hk, DhcpServerDraft.bind_ok₂]
    cases ht with
    | unencoded => rfl
    | fresh hs1 hs2 => simp only [uncurry_apply_pair, hs1, bind_ok, hs2]
    | conflict hcf hn =>
      simp only [uncurry_apply_pair, hcf, bind_ok, ↓reduceIte]
      rw [hn, DhcpServerDraft.bind_ok₂]
    | answers hcf hs1 =>
      simp only [uncurry_apply_pair, hcf, bind_ok, Bool.false_eq_true, ↓reduceIte, hs1]

/-- The effect lemma of `acknowledge::Server::acknowledge`. -/
theorem acknowledge_effect (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.Server M B O D J × Slice U8) :
    server.acknowledge.Server.acknowledge inst s r pool key kind out = ok res ↔
      AckRun inst s r pool key kind out res :=
  ⟨acknowledge_to_run inst s r pool key kind out res,
    acknowledge_of_run inst s r pool key kind out res⟩

end DhcpServerAck
