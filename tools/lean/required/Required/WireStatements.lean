import StatementPin
import WireProofs.Top.Clone
import WireProofs.Top.Refines

/-! The statement pins of the simulated network: for each statement, and for each file that has a part of its text, the hash
of the definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the
new pin goes in with the commit that changes the text. -/

/--
info: NetworkSpec 5270758098997674365
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 6062996408219921355
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 5202584378593660760
-/
#guard_msgs in
#statement_pin NetRefines.new_represents

/--
info: NetworkSpec 1761125178462656832
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 495545701869079272
-/
#guard_msgs in
#statement_pin NetRefines.translated_refines

/--
info: NetworkSpec 11720399840889825730
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 10131858626163430891
-/
#guard_msgs in
#statement_pin NetRefines.delivery_origin

/--
info: NetworkSpec 11069266847744240294
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 10137520450359113755
-/
#guard_msgs in
#statement_pin NetRefines.no_gateway_routes

/--
info: NetworkSpec 13202915935043569632
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 11396805523630439207
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 17383535259519187239
WireProofs.Lemmas.Setup 15572504989579884071
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 8988264778418714899
-/
#guard_msgs in
#statement_pin NetRefines.config_fixed

/--
info: NetworkSpec 13202915935043569632
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 3177242781298047208
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 1943006161327435839
-/
#guard_msgs in
#statement_pin NetRefines.memory_bound

/--
info: NetworkSpec 14367068806088408113
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 8181127917357450498
-/
#guard_msgs in
#statement_pin NetRefines.held_counted

/--
info: NetworkSpec 2197882492226380364
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 2713825866443822803
-/
#guard_msgs in
#statement_pin NetRefines.held_bytes_bound

/--
info: NetworkRefinement 7700212962485489
NetworkSpec 15130055531496069516
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 11041151897267034964
-/
#guard_msgs in
#statement_pin NetRefines.trusted_fixed

/--
info: NetworkRefinement 7700212962485489
NetworkSpec 4311708318075991666
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 11396805523630439207
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 17383535259519187239
WireProofs.Lemmas.Setup 15572504989579884071
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 9518279358052453070
-/
#guard_msgs in
#statement_pin NetRefines.untrusted_cannot_move_trusted

/--
info: NetworkRefinement 10117564838291818929
NetworkSpec 3841111099509537191
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 16959181286319665086
-/
#guard_msgs in
#statement_pin NetRefines.realizes

/--
info: NetworkRuns 1810493389860664252
NetworkSpec 10004067982496390364
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 16689039504964040340
-/
#guard_msgs in
#statement_pin NetRefines.gateway_reachable

/--
info: NetworkRefinement 11870570456110807418
NetworkRuns 8600750482925172603
NetworkSpec 3547777217904428042
WireProofs.Lemmas.Adapter 4053344536035025954
WireProofs.Lemmas.Basic 8050938419149634536
WireProofs.Lemmas.Header 7220750360252289044
WireProofs.Lemmas.Heap 1287773297532112487
WireProofs.Lemmas.Lookup 13233697331357623661
WireProofs.Lemmas.LookupBuild 13105660248031509756
WireProofs.Lemmas.Model 8980221594593382397
WireProofs.Lemmas.Setup 17638057771158868000
WireProofs.Step.View 1751001790817783204
WireProofs.Top.Refines 8977664073068454857
-/
#guard_msgs in
#statement_pin NetRefines.fair_gateway_execution

/--
info: CoreProofs.Lemmas.Copies 9296394119069115378
WireProofs.Top.Clone 18236915101652704015
-/
#guard_msgs in
#statement_pin RouterClone.network_copies
