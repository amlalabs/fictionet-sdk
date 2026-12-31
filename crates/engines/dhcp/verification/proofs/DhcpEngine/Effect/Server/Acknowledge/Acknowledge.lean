import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEngine.Effect.Values.DurLe
import DhcpEngine.Effect.Server.Receive.LeaseOf

/-! # `acknowledge::State::acknowledge`, the one place proofs read it

`acknowledge request pool key kind out`: a DHCPACK of the requested
address (`request_address`), its binding committed (RFC 2131 section 3.1
step 4). Nothing when the address may not be given (`binding_of`,
`grantable`), the hardware address quota is full (`hardware`,
`lease_within_quota`), no lease can be given (`answered`, `ack_lease`), no
row is free (`slot`) or the DHCPACK is not encoded (`params_of`, `acked`).
A selecting retry without an offer checks its binding and class options (`retry_ok`).
Else the binding is written (`commit`), and the client's held offers let go
(`forget_offer`) unless the request answers one; a DHCPACK whose parameters
conflict with the offer it answers (`table::conflicts`) is a DHCPNAK instead
(`nak`).

Form: branching. `AckRun` has one constructor per outcome up to the row
choice and `granted`, past it; `AckGrant` names the answers `granted` reads,
and `AckAfter` has one constructor per outcome after `acked`.
`acknowledge_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Encoding and checking a retry use the same request and binding. -/
abbrev ackContext (config : server.config.Config) (pool : Usize) (key : server.Key)
    (request : server.request.Request) (joined : Slice U8) (binding : server.Params) :
    server.select.Context :=
  { config, pool, key, request, joined, binding }

/-- The row committed in both paths when the checks succeed. -/
abbrev grantedBinding (pool : Usize) (key : server.Key) (hardware : server.Hardware)
    (address : U32) (expiry : Option U64) (params : server.Params) : server.Binding :=
  { pool, key, hardware, address := DhcpAddress.addr address, expires_s := expiry, state :=
    .Live, params }

/-- The answers an acknowledgement of `a` reads before it encodes the
DHCPACK: the client's row `row`, hardware address `hw`, the offer `offer` the
request answers, the lease and expiry, the row `sl` the binding takes, the
parameters `prm` of the client's row and the joined arena `j`. -/
structure AckGrant (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (a : U32) (row : Option Usize) (hw : server.Hardware)
    (offer : Option server.Offer) (lease : Duration) (exp : Option U64) (sl : Usize)
    (prm : server.Params) (j : Slice U8) : Prop where
  address : server.request.Request.request_address r = ok (some a)
  binding : server.receive.State.binding_of inst s pool key = ok row
  granted : server.receive.State.grantable inst s config pool key row a = ok true
  hardware : server.request.Request.hardware r = ok hw
  quota : server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok true
  answered : server.acknowledge.State.answered inst s pool key kind = ok offer
  leased : server.acknowledge.State.ack_lease inst s config r row offer a = ok (some (lease, exp))
  slotted : server.acknowledge.State.slot inst s row = ok (some sl)
  params : server.receive.State.params_of inst s row = ok prm
  joined : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j

/-- What an acknowledgement of `a` does once `acked` answered `o3`, its
buffer `out1`. -/
inductive AckAfter (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key) (hw : server.Hardware)
    (kind : server.receive.RequestKind) (row : Option Usize)
    (a : U32) (lease : Duration) (exp : Option U64) (sl : Usize) (out1 : Slice U8)
    (prm : server.Params) (j : Slice U8) :
    Option server.Offer → Option (Usize × server.Dest × server.Params) →
    Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  | unencoded {offer : Option server.Offer} :
      AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j offer none
          (none, s, out1)
  | refused {len : Usize} {dest : server.Dest} {recorded : server.Params}
      (retry : server.acknowledge.State.retry_ok inst s kind row
        (ackContext config pool key r j prm) recorded = ok false) :
      AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j none
          (some (len, dest, recorded))
        (none, s, out1)
  | fresh {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {s1 s2 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (retry : server.acknowledge.State.retry_ok inst s kind row
        (ackContext config pool key r j prm) recorded = ok true)
      (commit : server.acknowledge.State.commit inst s config sl
        (grantedBinding pool key hw a exp recorded) = ok s1)
      (forget : server.acknowledge.State.forget_offer inst s1 config key = ok s2) :
      AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j none
          (some (len, dest, recorded))
        (some (.Commit sl len dest), s2, out1)
  | conflict {o : server.Offer} {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {oc : server.Outcome} {out2 : Slice U8}
      (conflicts : server.table.conflicts o.params recorded
        (DhcpEffect.durLe (leaseOf o.lease_s) lease &&
          DhcpEffect.durLe lease (leaseOf o.lease_s)) = ok true)
      (nak : server.acknowledge.State.nak inst s config r pool out1 = ok (oc, out2)) :
      AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j (some o)
          (some (len, dest, recorded))
        (some oc, s, out2)
  | answers {o : server.Offer} {len : Usize} {dest : server.Dest} {recorded : server.Params}
      {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (conflicts : server.table.conflicts o.params recorded
        (DhcpEffect.durLe (leaseOf o.lease_s) lease &&
          DhcpEffect.durLe lease (leaseOf o.lease_s)) = ok false)
      (commit : server.acknowledge.State.commit inst s config sl
        (grantedBinding pool key hw a exp recorded) = ok s1) :
      AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j (some o)
          (some (len, dest, recorded))
        (some (.Commit sl len dest), s1, out1)

/-- A run of `acknowledge`, one constructor per outcome. -/
inductive AckRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8) :
    Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8 → Prop
  | no_address (address : server.request.Request.request_address r = ok none) :
      AckRun inst s config r pool key kind out (none, s, out)
  | refused {a : U32} {row : Option Usize}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.State.binding_of inst s pool key = ok row)
      (granted : server.receive.State.grantable inst s config pool key row a = ok false) :
      AckRun inst s config r pool key kind out (none, s, out)
  | over_quota {a : U32} {row : Option Usize} {hw : server.Hardware}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.State.binding_of inst s pool key = ok row)
      (granted : server.receive.State.grantable inst s config pool key row a = ok true)
      (hardware : server.request.Request.hardware r = ok hw)
      (quota : server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok false)
          :
      AckRun inst s config r pool key kind out (none, s, out)
  | no_lease {a : U32} {row : Option Usize} {hw : server.Hardware} {offer : Option server.Offer}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.State.binding_of inst s pool key = ok row)
      (granted : server.receive.State.grantable inst s config pool key row a = ok true)
      (hardware : server.request.Request.hardware r = ok hw)
      (quota : server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok true)
      (answered : server.acknowledge.State.answered inst s pool key kind =
        ok offer)
      (leased : server.acknowledge.State.ack_lease inst s config r row offer a = ok none) :
      AckRun inst s config r pool key kind out (none, s, out)
  | no_slot {a : U32} {row : Option Usize} {hw : server.Hardware} {offer : Option server.Offer}
      {lease : Duration} {exp : Option U64}
      (address : server.request.Request.request_address r = ok (some a))
      (binding : server.receive.State.binding_of inst s pool key = ok row)
      (granted : server.receive.State.grantable inst s config pool key row a = ok true)
      (hardware : server.request.Request.hardware r = ok hw)
      (quota : server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok true)
      (answered : server.acknowledge.State.answered inst s pool key kind =
        ok offer)
      (leased : server.acknowledge.State.ack_lease inst s config r row offer a =
        ok (some (lease, exp)))
      (slotted : server.acknowledge.State.slot inst s row = ok none) :
      AckRun inst s config r pool key kind out (none, s, out)
  | granted {a : U32} {row : Option Usize} {hw : server.Hardware} {offer : Option server.Offer}
      {lease : Duration} {exp : Option U64} {sl : Usize} {prm : server.Params}
      {j out1 : Slice U8} {o3 : Option (Usize × server.Dest × server.Params)}
      {res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8}
      (grant : AckGrant inst s config r pool key kind a row hw offer lease exp sl prm j)
      (acked : server.acknowledge.acked
        (ackContext config pool key r j prm)
        a lease out = ok (o3, out1))
      (after : AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j offer o3 res)
          :
      AckRun inst s config r pool key kind out res

theorem acknowledge_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (h : server.acknowledge.State.acknowledge inst s config r pool key kind out = ok res) :
    AckRun inst s config r pool key kind out res := by
  unfold server.acknowledge.State.acknowledge at h
  simp only [DhcpAddress.from_bits_eq, bind_ok] at h
  obtain ⟨oa, hoa, h⟩ := bind_ok_iff.1 h
  cases oa with
  | none => cases ok_inj h; exact .no_address hoa
  | some a =>
  obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
  obtain ⟨g, hg, h⟩ := bind_ok_iff.1 h
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .refused hoa hrow hg
  simp only [↓reduceIte] at h
  obtain ⟨hw, hhw, h⟩ := bind_ok_iff.1 h
  obtain ⟨q, hq, h⟩ := bind_ok_iff.1 h
  cases q
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h; exact .over_quota hoa hrow hg hhw hq
  simp only [↓reduceIte] at h
  obtain ⟨offer, hoff, h⟩ := bind_ok_iff.1 h
  obtain ⟨al, hal, h⟩ := bind_ok_iff.1 h
  cases al with
  | none => cases ok_inj h; exact .no_lease hoa hrow hg hhw hq hoff hal
  | some l =>
  obtain ⟨lease, exp⟩ := l
  obtain ⟨so, hso, h⟩ := bind_ok_iff.1 h
  cases so with
  | none => cases ok_inj h; exact .no_slot hoa hrow hg hhw hq hoff hal hso
  | some sl =>
  obtain ⟨prm, hprm, h⟩ := bind_ok_iff.1 h
  obtain ⟨j, hj, h⟩ := bind_ok_iff.1 h
  have grant : AckGrant inst s config r pool key kind a row hw offer lease exp sl prm j :=
    { address := hoa, binding := hrow, granted := hg, hardware := hhw, quota := hq,
      answered := hoff, leased := hal, slotted := hso, params := hprm, joined := hj }
  obtain ⟨⟨o3, out1⟩, hk, h⟩ := bind_ok_iff.1 h
  refine .granted grant hk ?_
  cases o3 with
  | none => cases ok_inj h; exact .unencoded
  | some x =>
  obtain ⟨len, dest, recorded⟩ := x
  cases offer with
  | none =>
    obtain ⟨retry, hr, h⟩ := bind_ok_iff.1 h
    cases retry
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .refused hr
    simp only [↓reduceIte] at h
    obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
    obtain ⟨s2, hs2, h⟩ := bind_ok_iff.1 h
    cases ok_inj h
    exact .fresh hr hs1 hs2
  | some o =>
    simp only [lease_of_eq, DhcpEffect.dur_le_eq, bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.1 h
    cases cf
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .answers hcf hs1
    · simp only [↓reduceIte] at h
      obtain ⟨⟨oc, out2⟩, hn, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .conflict hcf hn

private theorem ack_some_tail (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (r : server.request.Request) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) (kind : server.receive.RequestKind)
        (row : Option Usize)
    (a : U32) (offer : Option server.Offer)
    (lease : Duration) (exp : Option U64) (sl : Usize) (out1 : Slice U8) (prm : server.Params)
        (j : Slice U8)
    (length : Usize) (dest : server.Dest) (recorded : server.Params)
    (res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (ht : AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j offer
        (some (length, dest, recorded)) res) :
    (match (generalizing := false) offer with
      | none => do
        let retry ← server.acknowledge.State.retry_ok inst s kind row
          (ackContext config pool key r j prm) recorded
        if retry then do
          let self1 ← server.acknowledge.State.commit inst s config sl
            (grantedBinding pool key hw a exp recorded)
          let self2 ← server.acknowledge.State.forget_offer inst self1 config key
          ok (some (server.Outcome.Commit sl length dest), self2, out1)
        else ok (none, s, out1)
      | some o4 => do
        let offered ← server.receive.lease_of o4.lease_s
        let b2 ← dur_le offered lease
        let b3 ← dur_le lease offered
        let b4 ← server.table.conflicts o4.params recorded (b2 && b3)
        if b4 = true then do
          let (o5, out2) ← server.acknowledge.State.nak inst s config r pool out1
          ok (some o5, s, out2)
        else do
          let self1 ← server.acknowledge.State.commit inst s config sl
            (grantedBinding pool key hw a exp recorded)
          ok (some (server.Outcome.Commit sl length dest), self1, out1)) = ok res := by
  cases ht with
  | refused hr => simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | fresh hr hs1 hs2 => simp only [hr, bind_ok, ↓reduceIte, hs1, hs2]
  | conflict hcf hn =>
    simp only [lease_of_eq, DhcpEffect.dur_le_eq, hcf, bind_ok, ↓reduceIte]
    rw [hn, DhcpServerDraft.bind_ok₂]
  | answers hcf hs1 =>
    simp only [lease_of_eq, DhcpEffect.dur_le_eq, hcf, bind_ok, Bool.false_eq_true, ↓reduceIte, hs1]

private theorem ack_granted_tail (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (r : server.request.Request) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) (kind : server.receive.RequestKind)
        (row : Option Usize)
    (a : U32) (offer : Option server.Offer)
    (lease : Duration) (exp : Option U64) (sl : Usize) (prm : server.Params)
    (j out out1 : Slice U8) (o3 : Option (Usize × server.Dest × server.Params))
    (res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (hk : server.acknowledge.acked
      (ackContext config pool key r j prm)
      a lease out = ok (o3, out1))
    (ht : AckAfter inst s config r pool key hw kind row a lease exp sl out1 prm j offer o3 res) :
    (do
      let (o3', out1') ←
        server.acknowledge.acked
          (ackContext config pool key r j prm) a lease out
      match (generalizing := false) o3' with
      | none => ok (none, s, out1')
      | some r_1 =>
        let (length, dest, recorded) := r_1
        match (generalizing := false) offer with
        | none => do
          let retry ← server.acknowledge.State.retry_ok inst s kind row
            (ackContext config pool key r j prm) recorded
          if retry then do
            let self1 ← server.acknowledge.State.commit inst s config sl
              (grantedBinding pool key hw a exp recorded)
            let self2 ← server.acknowledge.State.forget_offer inst self1 config key
            ok (some (server.Outcome.Commit sl length dest), self2, out1')
          else ok (none, s, out1')
        | some o4 => do
          let offered ← server.receive.lease_of o4.lease_s
          let b2 ← dur_le offered lease
          let b3 ← dur_le lease offered
          let b4 ← server.table.conflicts o4.params recorded (b2 && b3)
          if b4 = true then do
            let (o5, out2) ← server.acknowledge.State.nak inst s config r pool out1'
            ok (some o5, s, out2)
          else do
            let self1 ← server.acknowledge.State.commit inst s config sl
              (grantedBinding pool key hw a exp recorded)
            ok (some (server.Outcome.Commit sl length dest), self1, out1')) = ok res := by
  rw [hk, DhcpServerDraft.bind_ok₂]
  cases o3 with
  | none => cases ht; rfl
  | some r_1 =>
    rcases r_1 with ⟨length, dest, recorded⟩
    exact ack_some_tail inst s config r pool key hw kind row a offer lease exp sl out1 prm j length
        dest recorded res ht

theorem acknowledge_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8)
    (hr : AckRun inst s config r pool key kind out res) :
    server.acknowledge.State.acknowledge inst s config r pool key kind out = ok res := by
  unfold server.acknowledge.State.acknowledge
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  cases hr with
  | no_address hoa => simp only [hoa, bind_ok]
  | refused hoa hrow hg =>
    simp only [hoa, bind_ok, hrow, hg, Bool.false_eq_true, ↓reduceIte]
  | over_quota hoa hrow hg hhw hq =>
    simp only [hoa, bind_ok, hrow, hg, ↓reduceIte, hhw, hq, Bool.false_eq_true]
  | no_lease hoa hrow hg hhw hq hoff hal =>
    simp only [hoa, bind_ok, hrow, hg, ↓reduceIte, hhw, hq, hoff, hal]
  | no_slot hoa hrow hg hhw hq hoff hal hso =>
    simp only [hoa, bind_ok, hrow, hg, ↓reduceIte, hhw, hq, hoff, hal, hso]
    rfl
  | granted g hk ht =>
    simp only [g.address, bind_ok, g.binding, g.granted, ↓reduceIte, g.hardware, g.quota,
      g.answered, g.leased, g.slotted, g.params, g.joined]
    exact ack_granted_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk ht

/-- The effect lemma of `acknowledge::State::acknowledge`. -/
theorem acknowledge_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (pool : Usize) (key : server.Key)
    (kind : server.receive.RequestKind) (out : Slice U8)
    (res : Option server.Outcome × server.State M B O D Pl J Po Va Pa Cl Cs Su × Slice U8) :
    server.acknowledge.State.acknowledge inst s config r pool key kind out = ok res ↔
      AckRun inst s config r pool key kind out res :=
  ⟨acknowledge_to_run inst s config r pool key kind out res,
    acknowledge_of_run inst s config r pool key kind out res⟩

end DhcpServerAck
