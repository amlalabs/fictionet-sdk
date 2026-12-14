import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Lemmas.Memory
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Bootstrap

/-! # The bootstrap permission

`permit_sim`: the application's call permitting a socket's bootstrap
permission (`ToUdp::PermitBootstrap`), handled as `rfc/udp`'s
`permitBootstrap`: permitted for a socket bound to a port, to every IPv4
address and to no remote, that no other socket shares the port of, in a memory
whose sockets may hold it; refused otherwise. `end_sim`: the call ending it
(`ToUdp::EndBootstrap`), handled as `endBootstrap`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

variable {mem} in
/-- Setting one socket's bootstrap permission keeps `Sim`, the reading's
state now with bootstrap ports `B'` that the new rows hold (`BootOk`). -/
theorem sim_set_boot
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) {at' : Usize} {s0 : Socket M P}
    {back : Option (Socket M P) → R} (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at' = ok (some s0))
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at' = ok (some s0, back)) (b : Bootstrap)
    {B' : List Udp.Host.ReceivePort}
    (hB : BootOk mem c (back (some { s0 with bootstrap := b })) B' n)
    {ups' : List Up'} (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim mem c ({ s with rows := back (some { s0 with bootstrap := b }) } :
      Udp X M P R AD) { q with host := { q.host with bootstrap := B' } } ups' n := by
  set s1 : Socket M P := { s0 with bootstrap := b } with hs1
  have hwrit := hRows.law.write s.rows at' s0 back hrm s1
  have hcnt := hwrit.count
  have hrows := hwrit.rows
  have hpo : portOfSock s1 = portOfSock s0 := rfl
  have conv : ∀ k sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) k = ok (some sk) →
      ∃ sk0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrows] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨s0, hrow, hpo, rfl⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  refine sim_frame hs [.rows] [.hostBootstrap] (by sim_same) (by sim_kept) ?_
  sim_rest
  case count => exact by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count (back (some s1)) = ok n; rw [hcnt, hs.count]
  case slots => exact by show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some s1)) = c.slotCount
                         rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hrow hrm, hs.slots]
  case' ports => refine fun p => ?_
  · show p ∈ q.host.ports ↔ _
    rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hbi, rfl⟩
      have hi := hbi.lt
      have hsi := hbi.row
      have hpi := hbi.bound
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, s1, { lt := hi, row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) i = _; rw [hrows]; simp), bound := hpi }, hpo.symm⟩
      · exact ⟨i, si, { lt := hi, row := (by show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) i = _; rw [hrows, ite_eq_right e]; exact hsi), bound := hpi }, rfl⟩
    · rintro ⟨i, si, hbi, rfl⟩
      have hi := hbi.lt
      have hsi := hbi.row
      have hpi := hbi.bound
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, { lt := hi, row := hsi0, bound := (by rw [← hpi']; exact hpi) }, hpoi⟩
  case' apart => refine fun i j si sj hi hj hsi hsj hpi hpj hij => ?_
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  case' rows => refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j = ok (some sj) at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
      have hr0 := hg j s0 hj hrow
      exact ⟨by rw [hu]; exact hr0.handle, RxQueue.socket hr0.rx rfl rfl rfl rfl, hr0.tx⟩
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) rfl (hu j)
  · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j = ok none at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; simp at hsj
    · rw [ite_eq_right e] at hsj
      obtain ⟨h1, h2⟩ := hgn j hj hsj
      exact ⟨h1, by rw [hu]; exact h2⟩
  case boot => exact hB

/-- What `permit_bootstrap`'s loop over the rows from `other` on gives: refused
`PortShared` with the rows unchanged, or the permission set on the socket `s0`
at `at'`, written back through `back`, when no other row from `other` on and
below `count` holds a socket bound to `port`. -/
inductive PermitOut {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (at' : Usize) (port : U16) (count other : Usize) (s0 : Socket M P)
    (back : Option (Socket M P) → R) : core.result.Result Unit BootstrapRefusal → R → Prop
  /-- Another socket shares the port. -/
  | shared : PermitOut rowsI t at' port count other s0 back (.Err .PortShared) t
  /-- No other socket shares it: the permission is set. -/
  | permitted
      (alone : ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
        rowsI.row t j = ok (some o) → j ≠ at' → o.port ≠ port) :
      PermitOut rowsI t at' port count other s0 back (.Ok ())
        (back (some { s0 with bootstrap := .Acquiring }))

/-- `permit_bootstrap`'s loop over the other rows: refused `PortShared` when
another socket is bound to `port`, else the permission is set on the socket
at `at'`. -/
theorem permit_loop_spec
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : R) (at' : Usize) (port : U16) (count : Usize) (s0 : Socket M P)
    (back : Option (Socket M P) → R)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t at' = ok (some s0, back)) :
    ∀ (k : Nat) (other : Usize), count.val - other.val = k →
      ∃ r t', Udp.permit_bootstrap_loop mem t at' port count other = ok (r, t') ∧
        PermitOut mem.fictionet_corelayerRowsSelf_RowsSocketInst t at' port count other s0 back r t' := by
  intro k
  induction k with
  | zero =>
    intro other hk
    have hlt : ¬ other < count := by scalar_tac
    refine ⟨.Ok (), back (some { s0 with bootstrap := .Acquiring }), ?_, .permitted ?_⟩
    · rw [Udp.permit_bootstrap_loop]; simp [hlt, hrm]
    · intro j hj hj'; omega
  | succ k ih =>
    intro other hk
    have hlt : other < count := by scalar_tac
    obtain ⟨o, _, hrowAt⟩ := hlaw.agree t other
    have ho := hrowAt.row
    obtain ⟨o1, ho1, ho1v⟩ : ∃ o1 : Usize, other + 1#usize = ok o1 ∧ o1.val = other.val + 1 := by
      have := Usize.add_spec (x := other) (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, t', hr, hm⟩ := ih o1 (by omega)
    have hnext : ∀ (hn : ∀ x, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t other = ok (some x) →
          other ≠ at' → x.port ≠ port),
        PermitOut mem.fictionet_corelayerRowsSelf_RowsSocketInst t at' port count other s0 back r t' := by
      intro hn
      cases hm with
      | shared => exact .shared
      | permitted h3 =>
        refine .permitted (fun j hj hj' x hx hne => ?_)
        by_cases e : j.val = other.val
        · have : j = other := UScalar.eq_of_val_eq e
          subst this; exact hn x hx hne
        · exact h3 j (by omega) hj' x hx hne
    rcases o with _ | x
    · refine ⟨r, t', ?_, hnext (fun x hx => by rw [ho] at hx; simp at hx)⟩
      rw [Udp.permit_bootstrap_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, ho1, hr]
    · by_cases hT : other ≠ at' ∧ x.port = port
      · refine ⟨.Err .PortShared, t, ?_, .shared⟩
        rw [Udp.permit_bootstrap_loop]
        simp [hlt, ho, hT.1, hT.2]
      · refine ⟨r, t', ?_, hnext (fun x' hx' hne => by
          rw [ho, Result.ok.injEq, Option.some.injEq] at hx'; subst hx'
          exact fun h => hT ⟨hne, h⟩)⟩
        rw [Udp.permit_bootstrap_loop]
        have hc : ¬ ((other != at') && (x.port == port)) = true := by
          intro h; apply hT; simpa using h
        simp only [hlt, ↓reduceIte, ho, bind_ok]
        rw [ite_eq_right (by simpa using hc)]
        simp only [ho1, bind_ok, hr]

/-- The application's call permitting a socket's bootstrap permission
(`ToUdp::PermitBootstrap`), handled as `rfc/udp`'s `permitBootstrap`:
permitted for a socket bound to a port, to every IPv4 address and to no
remote, that no other socket shares the port of, in a memory whose sockets
may hold it; refused otherwise. -/
theorem permit_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.PermitBootstrap hd) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host (.permitBootstrap (handlePort ups hd)) (.bootstrap r) host'
        (x, out) s' { q with host := host' } ups n ∧ SameSendQueues mem s.rows s'.rows) := by
  have hu : ∀ o j, handlePort (ups ++ [.answer (some (.Bootstrap hd o), out)]) j = handlePort ups j :=
    fun o j => by simp only [handlePort_append]
  have hrefused : Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
      (.bootstrap .refused) q.host := by simp [Udp.Host.Step]
  have hqh : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  have hB := hs.boot.mode
  have hBp := hs.boot.ports
  have hBa := hs.boot.acquiring
  have hrefuse : Udp.call mem s
      now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Refused), s, out) →
      ∃ x s', Returns (Udp.call mem s now (.PermitBootstrap hd) out) (x, s', out)
        (∃ r host', HostAnswer mem c q.host (.permitBootstrap (handlePort ups hd)) (.bootstrap r) host'
          (x, out) s' { q with host := host' } ups n ∧ SameSendQueues mem s.rows s'.rows) :=
    fun hc => ⟨_, s,
        { returns := hc,
          after := ⟨.refused, q.host,
            { step := hrefused, answer := rfl, sim := by rw [hqh]; exact sim_ups hs (hu .Refused) }, SameSendQueues.refl hRows s.rows⟩ }⟩
  have acquiring : BootstrapMode.acquiring
      mem s.bootstrap =
        ok (acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem hB]
    exact bootstrap_acquiring_spec mem c.boot s.bootstrap hs.bootstrapMode
  cases hcb : c.boot with
  | Off =>
    simp only [hB, hcb, acquiringOf] at acquiring
    apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hB, hcb]
  | Acquiring =>
  rw [hcb, acquiringOf] at acquiring
  have hB' := hB
  rw [hcb] at hB'
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  rcases o with _ | s0
  · apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro]
  by_cases hp0 : s0.port = 0#u16
  · apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro, hp0]
  by_cases har : (core.option.Option.is_some s0.address || core.option.Option.is_some s0.remote) = true
  · apply hrefuse
    have har2 : s0.address.isSome = true ∨ s0.remote.isSome = true := by
      simpa [core.option.Option.is_some] using har
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro, hp0, har2]
  have hna : s0.address = none := by
    cases h : s0.address
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hnr : s0.remote = none := by
    cases h : s0.remote
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.past s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨r, t', hloop, hm⟩ := permit_loop_spec (mem) hRows.law s.rows hd s0.port n s0 back hrm n.val 0#usize (by simp)
  cases hm with
  | shared =>
    apply hrefuse
    unfold Udp.call
    simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
    simp [hna, hnr, hs.count, hloop]
  | permitted hother =>
    have hcall0 : Udp.call mem s now (.PermitBootstrap hd) out =
        ok (some (.Bootstrap hd .Permitted),
          { s with rows := back (some { s0 with bootstrap := .Acquiring }) }, out) := by
      unfold Udp.call
      simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
      simp [hna, hnr, hs.count, hloop]
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hhd : handlePort ups hd = portOfSock s0 := by
      rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    set p := portOfSock s0 with hpdef
    have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, { lt := hn, row := hro, bound := hp0 }, rfl⟩
    have hpv : ∀ x : Socket M P, (portOfSock x).port = p.port → x.port = s0.port := fun x h =>
      UScalar.eq_of_val_eq h
    have hbind : Udp.Host.BootstrapBinding q.host.ports p := by
      refine UdpClause.bootstrapBinding_iff.2
        { port_ne := fun h => hp0 (UScalar.eq_of_val_eq (by simpa [hpdef, portOfSock] using h)),
          address := Or.inl (by simp [hpdef, portOfSock, hna]),
          remote := (by simp [hpdef, portOfSock, hnr, remoteOf]),
          alone := ?_ }
      intro q' hq' hne
      obtain ⟨j, sj, hbj, rfl⟩ := (hs.ports q').1 hq'
      have hj := hbj.lt
      have hsj := hbj.row
      have hsj0 := hbj.bound
      intro hpe
      by_cases e : j = hd
      · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
      · exact hother j (by simp) hj sj hsj e (hpv sj hpe)
    set s1 : Socket M P := { s0 with bootstrap := .Acquiring } with hs1
    have hwrit := hRows.law.write s.rows hd s0 back hrm s1
    have hrows := hwrit.rows
    set B' := p :: q.host.bootstrap.filter (fun x => x != p) with hB'
    have hboot : BootOk (mem) c (back (some s1)) B' n := by
      refine { mode := hB, ports := fun p' => ?_, acquiring := fun i si hi hsi hb => ?_ }
      · rw [hB', List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
        constructor
        · rintro (rfl | ⟨hin, hne⟩)
          · exact ⟨hd, s1, { lt := hn, row := (by rw [hrows]; simp), bound := hp0, acquiring := rfl, boot := hcb }, rfl⟩
          · obtain ⟨j, sj, hbat, rfl⟩ := (hBp p').1 hin
            have hsj := hbat.row
            have e : j ≠ hd := fun e => by
              subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
            exact ⟨j, sj, { hbat with row := by rw [hrows, ite_eq_right e]; exact hsj }, rfl⟩
        · rintro ⟨j, sj, hbat', rfl⟩
          have hj := hbat'.lt
          have hsj := hbat'.row
          have hsj0 := hbat'.bound
          have hsjb := hbat'.acquiring
          rw [hrows] at hsj
          by_cases e : j = hd
          · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact Or.inl rfl
          · rw [ite_eq_right e] at hsj
            refine Or.inr ⟨(hBp _).2 ⟨j, sj, { lt := hj, row := hsj, bound := hsj0, acquiring := hsjb, boot := hcb }, rfl⟩, fun hpe => ?_⟩
            exact hother j (by simp) hj sj hsj e (hpv sj (by rw [hpe]))
      · rw [hrows] at hsi
        by_cases e : i = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨hp0, hna, hnr⟩
        · rw [ite_eq_right e] at hsi
          exact hBa i si hi hsi hb
    refine ⟨_, _,
        { returns := hcall0,
          after := ⟨.permitted, { q.host with bootstrap := B' },
            { step := ⟨by rw [hhd]; exact hpmem, by rw [hhd]; exact hbind, by rw [hhd]⟩,
              answer := rfl,
              sim := ?_ }, SameSendQueues.write hRows hro hrm rfl rfl⟩ }⟩
    exact sim_set_boot hRows hs hro hrm .Acquiring hboot (hu .Permitted)

/-- The application's call ending a socket's bootstrap permission
(`ToUdp::EndBootstrap`), handled as `rfc/udp`'s `endBootstrap`. -/
theorem end_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.EndBootstrap hd) out) (x, s', out)
      (∃ host', HostAnswer mem c q.host (.endBootstrap (handlePort ups hd)) (.bootstrap .ended) host'
        (x, out) s' { q with host := host' } ups n ∧ SameSendQueues mem s.rows s'.rows) := by
  have hu : ∀ j, handlePort (ups ++ [.answer (some (.Bootstrap hd .Ended), out)]) j = handlePort ups j :=
    fun j => by simp only [handlePort_append]
  have hnull : ∀ x ∈ q.host.bootstrap, x ≠ nullPort := by
    intro x hx he
    obtain ⟨i, si, hbat, rfl⟩ := (hs.boot.ports x).1 hx
    have hsi0 := hbat.bound
    apply hsi0
    exact UScalar.eq_of_val_eq (by simpa [nullPort, portOfSock] using congrArg (·.port) he)
  have hfilt0 : q.host.bootstrap.filter (fun x => x != nullPort) = q.host.bootstrap :=
    List.filter_eq_self.2 (fun x hx => by simpa using hnull x hx)
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  rcases o with _ | s0
  · have hback := hRows.none_back s.rows hd back hrm
    have hh : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Bootstrap hd .Ended), s,
        { returns := ?_,
          after := ⟨q.host, { step := ?_, answer := rfl, sim := sim_ups hs hu }, SameSendQueues.refl hRows s.rows⟩ }⟩
    swap
    · rw [hh]
      show q.host = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hback]
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.past s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set s1 : Socket M P := { s0 with bootstrap := .Off } with hs1
  have hwrit := hRows.law.write s.rows hd s0 back hrm s1
  have hrows := hwrit.rows
  have hcall : Udp.call mem s now
      (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), { s with rows := back (some s1) }, out) := by
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hs1]
  by_cases hp0 : s0.port = 0#u16
  · have hh : handlePort ups hd = nullPort := by rw [(hg hd s0 hn hro).handle, ite_eq_left hp0]
    have hb0 : s0.bootstrap = .Off := by
      cases hb : s0.bootstrap with
      | Off => rfl
      | Acquiring => exact absurd hp0 (hs.boot.acquiring hd s0 hn hro hb).port_ne
    have hboot : BootOk mem c (back (some s1)) q.host.bootstrap n :=
      boot_replace hs.boot rfl hd s0 s1 hro hrows rfl (by rw [hb0]) rfl rfl
    refine ⟨_, _,
        { returns := hcall,
          after := ⟨{ q.host with bootstrap := q.host.bootstrap }, { step := ?_, answer := rfl, sim := ?_ }, SameSendQueues.write hRows hro hrm rfl rfl⟩ }⟩
    · rw [hh]
      show _ = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    exact sim_set_boot hRows hs hro hrm .Off hboot hu
  · have hh : handlePort ups hd = portOfSock s0 := by rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    have hother : ∀ j sj, j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
        j ≠ hd → portOfSock sj ≠ portOfSock s0 := fun j sj hj hsj hsj0 e he =>
      hs.apart j hd sj s0 hj hn hsj hro hsj0 hp0 e (by rw [he]; exact overlaps_refl _)
    have hboot : BootOk mem c (back (some s1))
        (q.host.bootstrap.filter (fun x => x != portOfSock s0)) n :=
      boot_close hs.boot hd s0 s1 hro hrows rfl hother
        (fun p => by rw [List.mem_filter, bne_iff_ne])
    refine ⟨_, _,
        { returns := hcall,
          after := ⟨{ q.host with bootstrap := q.host.bootstrap.filter (fun x => x != portOfSock s0) },
            { step := by rw [hh]; rfl,
              answer := rfl,
              sim := ?_ }, SameSendQueues.write hRows hro hrm rfl rfl⟩ }⟩
    exact sim_set_boot hRows hs hro hrm .Off hboot hu

end UdpLayerSim
