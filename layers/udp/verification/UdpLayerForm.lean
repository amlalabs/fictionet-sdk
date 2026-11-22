import UdpLayerRfc
import RfcFormUdp

/-! # The UDP layer's arrival as an event of `rfc/udp` read as core's `Rfc`

`Udp.Host.form` (`core/verification/rfc-form/RfcFormUdp.lean`) reads the host
rules of `rfc/udp` as core's `Rfc`: a log of events, each an event of
`Udp.Host.Step` with its result, which the RFC allows when it runs from a host
with no receive port. `take_form` states `UdpLayerRfc.take_rfc` in its terms:
after any log the RFC allows ending in the host state the layer's sockets
stand for, the layer's answer to a datagram from IP is one more event the RFC
allows. That event takes the datagram from below and nothing from above,
gives nothing up (a datagram delivered is held for the application's receive
operation), and gives IP the request for Port Unreachable exactly when the
layer refuses the datagram and RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an
ICMP error for it. The event it names matches the layer's result: an
`unclaimed` event for a refusal, a `reject` for a drop that leaves the layer
unchanged, a `deliver` for a datagram queued at the back of the socket's
queue, a `lost` for one its full queue dropped.

`take_form` follows from `take_rfc` alone. It is not in `Acceptance.lean`:
the RFC acceptance test refuses the constants of `core/verification/rfc-form`
(`Udp.Host.form`, `Udp.Host.Ev`, `Machines.Rfc.Runs`) under its check 2,
since they are neither an RFC spec nor definitions of `core/verification`
it can unfold; `take_rfc`, which it rests on, passes. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerForm

theorem take_form {Message : Type} {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (self : Udp M P R) (proto : U8) (dg : fictionet_interface_datagrams.Datagram Unit)
    (packet : Slice U8) (src dst : fictionet_core.addresses.Address) (octets : Slice U8)
    (st : Udp.Host.State) (a : Udp.Host.Arrival) (n : Usize)
    (facts : Udp.Host.Facts) (log : List (Udp.Host.Ev Message))
    (hset : facts.settings = {})
    (hrun : Machines.Rfc.Runs (fun st : Udp.Host.State => st = { ports := [] })
      (fun st (e : Udp.Host.Ev Message) st' => e.Factual facts ∧ Udp.Host.Step st e.event e.result st')
      log st)
    (hends : fictionet_interface_datagrams.DatagramTuple.ends_in dg packet = ok (src, dst))
    (hbin : fictionet_interface_datagrams.DatagramTuple.bytes_in dg packet = ok octets)
    (hbytes : a.bytes = octs octets.val)
    (haddr : fromIp src dst a)
    (hip : ∀ ctx, a.ctx {} = some ctx → ctx.sourceInvalid = false ∧ Udp.IpDelivery ctx ∧
      (ctx.specificDestination = some ctx.addrs.dst ∨
        ∀ i s, rowsI.row self.rows i = ok (some s) → s.address = none))
    (hopt : a.options = [])
    (hM : lawful refM mutM) (hP : lawful refP mutP)
    (hR : ∀ i, ∃ o back, rowsI.row self.rows i = ok o ∧ rowsI.row_mut self.rows i = ok (o, back))
    (hn : rowsI.count self.rows = ok n)
    (hports : ∀ p, p ∈ st.ports ↔ ∃ i s, i.val < n.val ∧ rowsI.row self.rows i = ok (some s) ∧
      s.port ≠ 0#u16 ∧ p.port = s.port.val ∧ p.remote = none ∧
      p.address.map Udp.Host.Address.octets = localOf s.address)
    (hwait : ∀ i s p, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.rx.len ≠ 0#usize →
      p ∈ st.ports → p.port = s.port.val →
      p.address.map Udp.Host.Address.octets = localOf s.address → st.Waiting p)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → ∀ met pay,
      refM.as_ref s.rx.meta = ok met → refP.as_ref s.rx.payload = ok pay →
      0 < met.length ∧ Udp.maxLength - Udp.headerLen ≤ pay.length ∧
      pay.length + Udp.maxLength ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
      s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
      (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
        ∀ m ∈ met.val[s.rx.start.val]?, m.offset.val ≤ pay.length)) :
    ∃ r self', Udp.take refM mutM refP mutP rowsI self (.Upward (.Transport proto dg)) packet =
        ok (r, self') ∧
      ∃ ar : Udp.Host.ArrivalResult,
        (Udp.Host.form Message facts).Allowed
          (log ++ [⟨.arrival facts.settings a, .arrival ar⟩]) ∧
        (Udp.Host.form Message facts).below ⟨.arrival facts.settings a, .arrival ar⟩ =
          [.arrival a] ∧
        (Udp.Host.form Message facts).above ⟨.arrival facts.settings a, .arrival ar⟩ = [] ∧
        (Udp.Host.form Message facts).up ⟨.arrival facts.settings a, .arrival ar⟩ = [] ∧
        ((Udp.Host.form Message facts).down ⟨.arrival facts.settings a, .arrival ar⟩ =
            [.portUnreachable a] ↔
          (r = .Refused { datagram := () } ∧
            ∀ ctx, a.ctx {} = some ctx → ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs)) ∧
        match ar with
        | .unclaimed _ => r = .Refused { datagram := () } ∧ self' = self
        | .reject _ _ _ => r = .Done ∧ self' = self
        | .lost _ _ => r = .Done
        | .deliver _ _ _ _ => r = .Done ∧ ∃ i s back q,
            rowsI.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some { s with rx := q }) } ∧
            q.len.val = s.rx.len.val + 1 := by
  classical
  obtain ⟨r, self', ht, ctx, hctx, hm⟩ :=
    take_rfc refM mutM refP mutP rowsI self proto dg packet src dst octets st a n hends hbin hbytes
      haddr hip hopt hM hP hR hn hports hwait hq
  refine ⟨r, self', ht, ?_⟩
  have step : ∀ ar, Udp.Host.ArrivalAllowed st {} a ar →
      (Udp.Host.form Message facts).Allowed (log ++ [⟨.arrival facts.settings a, .arrival ar⟩]) :=
    fun ar h => ⟨_, Machines.Rfc.Runs.snoc hrun ⟨rfl, by rw [hset]; exact ⟨h, rfl⟩⟩⟩
  rcases r with _ | _ | ⟨⟨⟩⟩
  · rcases hm with ⟨hself, ⟨e, he⟩, -⟩ | ⟨-, -, -, p, d, -, -, -, -, hl, -⟩ |
        ⟨i, s, back, p, d, q, hrm, hself, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, hql, -⟩
    · refine ⟨.reject e false false, step _ he, rfl, rfl, rfl, ?_, rfl, hself⟩
      simp [Udp.Host.form, Machines.Rfc.ofSteps, Udp.Host.Ev.down]
    · refine ⟨.lost p d, step _ hl, rfl, rfl, rfl, ?_, rfl⟩
      simp [Udp.Host.form, Machines.Rfc.ofSteps, Udp.Host.Ev.down]
    · refine ⟨.deliver p d [] none, step _ hd, rfl, rfl, rfl, ?_, rfl, i, s, back, q, hrm, hself,
        hql⟩
      simp [Udp.Host.form, Machines.Rfc.ofSteps, Udp.Host.Ev.down]
  · exact absurd hm id
  · obtain ⟨hself, hfalse, htrue, -⟩ := hm
    by_cases hf : Udp.Host.IcmpErrorForbidden a ctx.addrs
    · refine ⟨.unclaimed false, step _ hfalse, rfl, rfl, rfl, ?_, rfl, hself⟩
      simp [Udp.Host.form, Machines.Rfc.ofSteps, Udp.Host.Ev.down]
      exact ⟨ctx, hctx, hf⟩
    · obtain ⟨ctx', hctx', hin, -⟩ := htrue hf
      refine ⟨.unclaimed true, step _ ⟨ctx', hctx', hin⟩, rfl, rfl, rfl, ?_, rfl, hself⟩
      simp [Udp.Host.form, Machines.Rfc.ofSteps, Udp.Host.Ev.down]
      intro c hc
      rw [hctx, Option.some.injEq] at hc
      subst hc
      exact hf

#print axioms take_form

end UdpLayerForm
