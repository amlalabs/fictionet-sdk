import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.Bind

/-! # Top projections for UDP layer facts, bootstrap mode, queue placement, and bound receive queues -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

/-- The host send facts carried by `LayerFactsOf`. -/
theorem layerFacts_send_facts {c : Cfg} {facts : Udp.Host.Facts}
    (h : LayerFactsOf c facts) : facts.sendFacts = sendFactsOf c :=
  h.send_facts

/-- The memory bootstrap mode carried by `BootOk`. -/
theorem bootOk_mode {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {c : Cfg} {rows : R} {boots : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c rows boots n) : mem.BOOTSTRAP = ok c.boot :=
  h.mode

/-- A valid queue placement stays within the payload buffer length. -/
theorem placement_fits {M P : Type} {q : Queue M P} {len : Usize}
    {met : Slice Meta} {pay : Slice U8} {at' : Usize}
    (h : Placement q len met pay at') : at'.val + len.val ≤ pay.length :=
  h.fits

/-- A socket whose receive queue holds a datagram is bound (`sock.port ≠ 0#u16`). -/
theorem rxQueue_bound_of_cons {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {c : Cfg} {held : List Udp.Host.Held} {sock : Socket M P}
    {es : List Meta} {met₀ met : Slice Meta} {pay₀ pay : Slice U8}
    {m : Meta} {rest : List Meta}
    (rx : RxQueue refM refP c held sock es met₀ pay₀)
    (v : View refM refP sock.rx (m :: rest) met pay) :
    sock.port ≠ 0#u16 := fun free => by
  have none_ := rx.unbound free
  subst none_
  cases (view_det v rx.view).1

#print axioms layerFacts_send_facts
#print axioms bootOk_mode
#print axioms placement_fits
#print axioms rxQueue_bound_of_cons

end UdpLayerTop
