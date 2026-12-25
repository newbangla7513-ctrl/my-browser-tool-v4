@echo off
chcp 65001 >nul
echo Installing packages...
python -m pip install --upgrade pip
python -m pip install -r requirements.txt pyinstaller
echo.
echo Building EXE...
pyinstaller --noconfirm --onedir --windowed --name BrowserTool --collect-all PyQt6 --collect-all PyQt6.QtWebEngineCore --collect-all PyQt6.QtWebEngineWidgets --collect-binaries PyQt6 app.py
echo.
echo Done. Open the folder: dist\BrowserTool  and run BrowserTool.exe
pause
