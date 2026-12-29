/* 4 MiB of code memory at 0 and 4 MiB of RAM: QEMU's mps2-an386 (Cortex-M4). */
MEMORY {
  FLASH (rx) : ORIGIN = 0x00000000, LENGTH = 4M
  RAM (rwx)  : ORIGIN = 0x20000000, LENGTH = 4M
}
ENTRY(reset)
_stack_top = ORIGIN(RAM) + LENGTH(RAM);
SECTIONS {
  .text   : { LONG(_stack_top); LONG(reset); *(.text .text.*) } > FLASH
  .rodata : ALIGN(8) { *(.rodata .rodata.*) } > FLASH
  .data   : ALIGN(8) { _data = .; *(.data .data.*); . = ALIGN(4); _edata = .; } > RAM AT > FLASH
  _data_load = LOADADDR(.data);
  .bss (NOLOAD) : ALIGN(8) { _bss = .; *(.bss .bss.*); . = ALIGN(8); _ebss = .; } > RAM
  /DISCARD/ : { *(.ARM.exidx .ARM.exidx.*) *(.ARM.extab .ARM.extab.*) }
}
