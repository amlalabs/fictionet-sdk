import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable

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

/-- Setting one socket's bootstrap permission keeps `Sim`, the reading's
state now with bootstrap ports `B'` that the new rows hold (`BootOk`). -/
theorem sim_set_boot {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {refA : core.convert.AsRef AD memory.Addresses} {BOOT : Result Bootstrap}
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) {at' : Usize} {s0 : Socket M P}
    {back : Option (Socket M P) → R} (hrow : rowsI.row s.rows at' = ok (some s0))
    (hrm : rowsI.row_mut s.rows at' = ok (some s0, back)) (b : Bootstrap)
    {B' : List Udp.Host.ReceivePort}
    (hB : BootOk rowsI BOOT c (back (some { s0 with bootstrap := b })) B' n)
    {ups' : List Up'} (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim refM refP rowsI refA BOOT c ({ s with rows := back (some { s0 with bootstrap := b }) } :
      Udp X M P R AD) { q with host := { q.host with bootstrap := B' } } ups' n := by
  set s1 : Socket M P := { s0 with bootstrap := b } with hs1
  obtain ⟨hcnt, hrows⟩ := hRows.1.2 s.rows at' s0 back hrm s1
  have hpo : portOfSock s1 = portOfSock s0 := rfl
  have conv : ∀ k sk, rowsI.row (back (some s1)) k = ok (some sk) →
      ∃ sk0, rowsI.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrows] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨s0, hrow, hpo, rfl⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  refine ⟨hs.config, hs.ephemeral,
    by show rowsI.count (back (some s1)) = ok n; rw [hcnt, hs.count],
    by show Udp.Host.udpSlotCount rowsI (back (some s1)) = c.slotCount
       rw [udpSlotCount_row_mut rowsI hRows hs.count hrow hrm, hs.slots],
    fun p => ?_, hs.nodup, fun i j si sj hi hj hsi hsj hpi hpj hij => ?_, hs.heldPorts, hs.errs,
    hs.sentBound, ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩,
    fun i hi => by rw [hu]; exact hs.far i hi, hB, hs.bootstrapMode⟩
  · show p ∈ q.host.ports ↔ _
    rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, s1, hi, by show rowsI.row (back (some s1)) i = _; rw [hrows]; simp, hpi, hpo.symm⟩
      · exact ⟨i, si, hi, by show rowsI.row (back (some s1)) i = _; rw [hrows, ite_eq_right e]; exact hsi,
          hpi, rfl⟩
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, hi, hsi0, by rw [← hpi']; exact hpi, hpoi⟩
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  · change rowsI.row (back (some s1)) j = ok (some sj) at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
      have hr0 := hg j s0 hj hrow
      exact ⟨by rw [hu]; exact hr0.handle, hr0.rx, hr0.tx⟩
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) rfl (hu j)
  · change rowsI.row (back (some s1)) j = ok none at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; simp at hsj
    · rw [ite_eq_right e] at hsj
      obtain ⟨h1, h2⟩ := hgn j hj hsj
      exact ⟨h1, by rw [hu]; exact h2⟩

/-- `permit_bootstrap`'s loop over the other rows: refused `PortShared` when
another socket is bound to `port`, else the permission is set on the socket
at `at'`. -/
theorem permit_loop_spec {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : R) (at' : Usize) (port : U16) (count : Usize) (s0 : Socket M P)
    (back : Option (Socket M P) → R)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t at' = ok (some s0, back)) :
    ∀ (k : Nat) (other : Usize), count.val - other.val = k →
      ∃ r t', Udp.permit_bootstrap_loop mem t at' port count other = ok (r, t') ∧
        ((r = .Err .PortShared ∧ t' = t) ∨
          (r = .Ok () ∧ t' = back (some { s0 with bootstrap := .Acquiring }) ∧
            ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
              mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some o) →
              j ≠ at' → o.port ≠ port)) := by
  intro k
  induction k with
  | zero =>
    intro other hk
    have hlt : ¬ other < count := by scalar_tac
    refine ⟨.Ok (), back (some { s0 with bootstrap := .Acquiring }), ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · rw [Udp.permit_bootstrap_loop]; simp [hlt, hrm]
    · intro j hj hj'; omega
  | succ k ih =>
    intro other hk
    have hlt : other < count := by scalar_tac
    obtain ⟨o, -, ho, -⟩ := hlaw.1 t other
    obtain ⟨o1, ho1, ho1v⟩ : ∃ o1 : Usize, other + 1#usize = ok o1 ∧ o1.val = other.val + 1 := by
      have := Usize.add_spec (x := other) (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, t', hr, hm⟩ := ih o1 (by omega)
    have hnext : ∀ (hn : ∀ x, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t other = ok (some x) →
          other ≠ at' → x.port ≠ port),
        (r = .Err .PortShared ∧ t' = t) ∨
          (r = .Ok () ∧ t' = back (some { s0 with bootstrap := .Acquiring }) ∧
            ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
              mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some o) →
              j ≠ at' → o.port ≠ port) := by
      intro hn
      rcases hm with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, fun j hj hj' x hx hne => ?_⟩
        by_cases e : j.val = other.val
        · have : j = other := UScalar.eq_of_val_eq e
          subst this; exact hn x hx hne
        · exact h3 j (by omega) hj' x hx hne
    rcases o with _ | x
    · refine ⟨r, t', ?_, hnext (fun x hx => by rw [ho] at hx; simp at hx)⟩
      rw [Udp.permit_bootstrap_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, ho1, hr]
    · by_cases hT : other ≠ at' ∧ x.port = port
      · refine ⟨.Err .PortShared, t, ?_, Or.inl ⟨rfl, rfl⟩⟩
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
theorem permit_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
        (.PermitBootstrap hd) out = ok (x, s', out) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
          (.bootstrap r) host' ∧
        answerUp (x, out) (.result (.bootstrap r)) ∧
        Sim refM refP rowsI refA BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  have hu : ∀ o j, handlePort (ups ++ [.answer (some (.Bootstrap hd o), out)]) j = handlePort ups j :=
    fun o j => by simp only [handlePort_append]
  have hrefused : Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
      (.bootstrap .refused) q.host := by simp [Udp.Host.Step]
  have hqh : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  obtain ⟨hB, hBp, hBa⟩ := hs.boot
  have hrefuse : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s
      now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Refused), s, out) →
      ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
          (.PermitBootstrap hd) out = ok (x, s', out) ∧
        ∃ r host', Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
            (.bootstrap r) host' ∧
          answerUp (x, out) (.result (.bootstrap r)) ∧
          Sim refM refP rowsI refA BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n :=
    fun hc => ⟨_, s, hc, .refused, q.host, hrefused, rfl, by rw [hqh]; exact sim_ups hs (hu .Refused)⟩
  have acquiring : BootstrapMode.acquiring
      (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s.bootstrap =
        ok (acquiringOf c.boot) := by
    rw [hB]
    exact bootstrap_acquiring_spec c.boot refM mutM refP mutP rowsI refA s.bootstrap hs.bootstrapMode
  cases hcb : c.boot with
  | Off =>
    simp only [hB, hcb, acquiringOf] at acquiring
    apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hB, hcb]
  | Acquiring =>
  rw [hcb, acquiringOf] at acquiring
  have hB' := hB
  rw [hcb] at hB'
  subst hB'
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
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
    have := hRows.2.1 s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨r, t', hloop, hm⟩ := permit_loop_spec (⟨ok .Acquiring, refM, mutM, refP, mutP, rowsI, refA⟩ :
    memory.Memory X M P R AD) hRows.1 s.rows hd s0.port n s0 back hrm n.val 0#usize (by simp)
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hother⟩
  · apply hrefuse
    unfold Udp.call
    simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
    simp [hna, hnr, hs.count, hloop]
  · have hcall0 : Udp.call (⟨ok .Acquiring, refM, mutM, refP, mutP, rowsI, refA⟩ :
        memory.Memory X M P R AD) s now (.PermitBootstrap hd) out =
        ok (some (.Bootstrap hd .Permitted),
          { s with rows := back (some { s0 with bootstrap := .Acquiring }) }, out) := by
      unfold Udp.call
      simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
      simp [hna, hnr, hs.count, hloop]
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hhd : handlePort ups hd = portOfSock s0 := by
      rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    set p := portOfSock s0 with hpdef
    have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, hn, hro, hp0, rfl⟩
    have hpv : ∀ x : Socket M P, (portOfSock x).port = p.port → x.port = s0.port := fun x h =>
      UScalar.eq_of_val_eq h
    have hbind : Udp.Host.BootstrapBinding q.host.ports p := by
      refine ⟨fun h => hp0 (UScalar.eq_of_val_eq (by simpa [hpdef, portOfSock] using h)),
        Or.inl (by simp [hpdef, portOfSock, hna]), by simp [hpdef, portOfSock, hnr, remoteOf], ?_⟩
      intro q' hq' hne
      obtain ⟨j, sj, hj, hsj, hsj0, rfl⟩ := (hs.ports q').1 hq'
      intro hpe
      by_cases e : j = hd
      · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
      · exact hother j (by simp) hj sj hsj e (hpv sj hpe)
    set s1 : Socket M P := { s0 with bootstrap := .Acquiring } with hs1
    obtain ⟨-, hrows⟩ := hRows.1.2 s.rows hd s0 back hrm s1
    set B' := p :: q.host.bootstrap.filter (fun x => x != p) with hB'
    have hboot : BootOk rowsI (ok .Acquiring) c (back (some s1)) B' n := by
      refine ⟨hB, fun p' => ?_, fun i si hi hsi hb => ?_⟩
      · rw [hB', List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, hBp p']
        constructor
        · rintro (rfl | ⟨⟨j, sj, hj, hsj, hsj0, hsjb, -, rfl⟩, hne⟩)
          · exact ⟨hd, s1, hn, by rw [hrows]; simp, hp0, rfl, hcb, rfl⟩
          · have e : j ≠ hd := fun e => by
              subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
            exact ⟨j, sj, hj, by rw [hrows, ite_eq_right e]; exact hsj, hsj0, hsjb, hcb, rfl⟩
        · rintro ⟨j, sj, hj, hsj, hsj0, hsjb, -, rfl⟩
          rw [hrows] at hsj
          by_cases e : j = hd
          · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact Or.inl rfl
          · rw [ite_eq_right e] at hsj
            refine Or.inr ⟨⟨j, sj, hj, hsj, hsj0, hsjb, hcb, rfl⟩, fun hpe => ?_⟩
            exact hother j (by simp) hj sj hsj e (hpv sj (by rw [hpe]))
      · rw [hrows] at hsi
        by_cases e : i = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨hp0, hna, hnr⟩
        · rw [ite_eq_right e] at hsi
          exact hBa i si hi hsi hb
    refine ⟨_, _, hcall0, .permitted, { q.host with bootstrap := B' },
      ⟨by rw [hhd]; exact hpmem, by rw [hhd]; exact hbind, by rw [hhd]⟩, rfl, ?_⟩
    exact sim_set_boot hRows hs hro hrm .Acquiring hboot (hu .Permitted)

/-- The application's call ending a socket's bootstrap permission
(`ToUdp::EndBootstrap`), handled as `rfc/udp`'s `endBootstrap`. -/
theorem end_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
        (.EndBootstrap hd) out = ok (x, s', out) ∧
      ∃ host', Udp.Host.Step (Message := Msg) q.host (.endBootstrap (handlePort ups hd))
          (.bootstrap .ended) host' ∧
        answerUp (x, out) (.result (.bootstrap .ended)) ∧
        Sim refM refP rowsI refA BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  have hu : ∀ j, handlePort (ups ++ [.answer (some (.Bootstrap hd .Ended), out)]) j = handlePort ups j :=
    fun j => by simp only [handlePort_append]
  have hnull : ∀ x ∈ q.host.bootstrap, x ≠ nullPort := by
    intro x hx he
    obtain ⟨i, si, -, -, hsi0, -, -, rfl⟩ := (hs.boot.2.1 x).1 hx
    apply hsi0
    exact UScalar.eq_of_val_eq (by simpa [nullPort, portOfSock] using congrArg (·.port) he)
  have hfilt0 : q.host.bootstrap.filter (fun x => x != nullPort) = q.host.bootstrap :=
    List.filter_eq_self.2 (fun x hx => by simpa using hnull x hx)
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  rcases o with _ | s0
  · have hback := hRows.2.2 s.rows hd back hrm
    have hh : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Bootstrap hd .Ended), s, ?_, q.host, ?_, rfl, sim_ups hs hu⟩
    swap
    · rw [hh]
      show q.host = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hback]
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.2.1 s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set s1 : Socket M P := { s0 with bootstrap := .Off } with hs1
  obtain ⟨-, hrows⟩ := hRows.1.2 s.rows hd s0 back hrm s1
  have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
      (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), { s with rows := back (some s1) }, out) := by
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hs1]
  by_cases hp0 : s0.port = 0#u16
  · have hh : handlePort ups hd = nullPort := by rw [(hg hd s0 hn hro).handle, ite_eq_left hp0]
    have hb0 : s0.bootstrap = .Off := by
      cases hb : s0.bootstrap with
      | Off => rfl
      | Acquiring => exact absurd hp0 (hs.boot.2.2 hd s0 hn hro hb).1
    have hboot : BootOk rowsI BOOT c (back (some s1)) q.host.bootstrap n :=
      boot_replace hs.boot rfl hd s0 s1 hro hrows rfl (by rw [hb0]) rfl rfl
    refine ⟨_, _, hcall, { q.host with bootstrap := q.host.bootstrap }, ?_, rfl, ?_⟩
    · rw [hh]
      show _ = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    exact sim_set_boot hRows hs hro hrm .Off hboot hu
  · have hh : handlePort ups hd = portOfSock s0 := by rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
        j ≠ hd → portOfSock sj ≠ portOfSock s0 := fun j sj hj hsj hsj0 e he =>
      hs.apart j hd sj s0 hj hn hsj hro hsj0 hp0 e (by rw [he]; exact overlaps_refl _)
    have hboot : BootOk rowsI BOOT c (back (some s1))
        (q.host.bootstrap.filter (fun x => x != portOfSock s0)) n :=
      boot_close hs.boot hd s0 s1 hro hrows rfl hother
        (fun p => by rw [List.mem_filter, bne_iff_ne])
    refine ⟨_, _, hcall, { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != portOfSock s0) },
      by rw [hh]; rfl, rfl, ?_⟩
    exact sim_set_boot hRows hs hro hrm .Off hboot hu

end UdpLayerSim
