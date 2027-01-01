import IpLayer.Top.Admission.HeaderAnswers
import IpLayer.Top.Admission.InOrder
import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.Routed.Inv

/-! # What is read of a host with static routes

`RoutedInv.reads`: `hostView` is what such a host has in memory. `RoutedInv.inside_answers`: so it says of every
address whether a packet to it stays inside, and decides the header of one that does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The reading of the host `host` with these settings and addresses, and these routes in the order it tries them. -/
def hostView (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : IpAdmissionView where
  config := c
  addresses4 := e4
  addresses6 := e6
  routes4 := r4
  routes6 := r6
  redirect4 := redirOf host
  router4 := host.redirect4_router
  stored := host.now

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The routes of the reading are in the order tried. -/
theorem RoutedInv.tried4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    (hostView c e4 e6 r4 r6 host).tried4 = r4 := by
  obtain ⟨_, _, _, rfl⟩ := inv.routes4Take
  exact triedOrder_again _ _

theorem RoutedInv.tried6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    (hostView c e4 e6 r4 r6 host).tried6 = r6 := by
  obtain ⟨_, _, _, rfl⟩ := inv.routes6Take
  exact triedOrder_again _ _

theorem RoutedInv.reads (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    IpAdmissionReads mem s.host (hostView c e4 e6 r4 r6 s.host) := by
  obtain ⟨a4, run4, fits4, is4⟩ := inv.addr4
  obtain ⟨a6, run6, fits6, is6⟩ := inv.addr6
  obtain ⟨t4, table4, _, rows4⟩ := inv.routes4Take
  obtain ⟨t6, table6, _, rows6⟩ := inv.routes6Take
  exact ⟨inv.cfgEq.symm, rfl, rfl, rfl, ⟨a4, run4, fits4, is4.symm⟩,
    ⟨a6, run6, fits6, by dsimp only [hostView]; cases e6; congr; exact is6.symm; exact inv.six.networks; exact inv.six.duplicates⟩,
        ⟨t4, table4, (inv.tried4 _).trans rows4.symm⟩, ⟨t6, table6, (inv.tried6 _).trans rows6.symm⟩⟩

/-- Any reading of the host is that one, once its routes are listed in the order tried. -/
theorem RoutedInv.view_eq (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {view : IpAdmissionView}
    (reads : IpAdmissionReads mem s.host view) :
    view.inOrder = hostView c e4 e6 r4 r6 s.host := by
  obtain ⟨config, stored, redirect, router, ⟨_, a4, _, is4⟩, ⟨_, a6, _, is6⟩, ⟨_, t4, rows4⟩, ⟨_, t6, rows6⟩⟩ := reads
  obtain ⟨config', stored', redirect', router', ⟨_, a4', _, is4'⟩, ⟨_, a6', _, is6'⟩, ⟨_, t4', rows4'⟩, ⟨_, t6', rows6'⟩⟩ :=
    inv.reads
  cases Library.ok_inj (a4.symm.trans a4')
  cases Library.ok_inj (a6.symm.trans a6')
  cases Library.ok_inj (t4.symm.trans t4')
  cases Library.ok_inj (t6.symm.trans t6')
  cases view
  exact (IpAdmissionView.mk.injEq ..).mpr ⟨config.trans config'.symm, is4.trans is4'.symm, is6.trans is6'.symm,
    (rows4.trans rows4'.symm).trans (inv.tried4 _), (rows6.trans rows6'.symm).trans (inv.tried6 _), rfl, rfl,
    redirect.trans redirect'.symm, router.trans router'.symm, stored.trans stored'.symm⟩

/-- IP answers every request for a header to the link. -/
theorem RoutedInv.header_answers (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : ∃ o, Host.header_for mem s.host rq = ok o := by
  obtain ⟨_, learned4, _⟩ := inv.pmtu4
  obtain ⟨_, learned6, _⟩ := inv.pmtu
  have most := inv.cfgOk.mtu_le
  exact header_out_answers inv.reads learned4 learned6 (by rw [inv.pmax.payload4]; omega) (by rw [inv.pmax.payload6]; omega) rq

theorem RoutedInv.inside_answers (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    (∃ b, Host.takes_local mem s.host rq.destination = ok b) ∧ ∃ o, Ip.header_inside mem s rq = ok o := by
  obtain ⟨_, learned4, _⟩ := inv.pmtu4
  obtain ⟨_, learned6, _⟩ := inv.pmtu
  exact ⟨⟨_, inv.reads.takes_local_run _⟩, header_inside_answers inv.reads learned4 learned6 rq⟩

end IpLayerTop
